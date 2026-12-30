import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakageRows
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftNormal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

/-! Physical energy and retained prices on the same spectral resolution. The
uncovered part needs no retained price until the next actual change. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private spectral_hasSum from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage
open private seed_add_support from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep

/-- Data common to all three increases. The low faces include all their copies. -/
structure ShiftRows (c : Constants) where
  C : ℝ
  hC : 1 ≤ C
  R₀ : ℝ
  hR : Real.exp 1 ≤ R₀
  patch : SpinShellObservable (ResponseRetainedRow → Prop)
  top : ℝ
  order : ResponseRetainedRow ≃ ℕ
  low : ∀ n, Shell n → Spins n → Prop

/-- Ordinary price in the placed coordinates. -/
def ShiftCap (c : Constants) (A : ℝ) (v : completedHilbert.E) : Prop :=
  (base c).F.energy.P (Iic A) v = v

variable {c : Constants} {A B : ℝ} {v : completedHilbert.E}

theorem ShiftCap.mono (h : ShiftCap c A v) (hAB : A ≤ B) : ShiftCap c B v := by
  have hp := leakage_project (base c).F.energy measurableSet_Iic measurableSet_Iic
    (Iic_subset_Iic.mpr hAB) v
  unfold ShiftCap at *
  rwa [h] at hp

theorem ShiftCap.sum {ι : Type*} {I : Finset ι} {f : ι → completedHilbert.E}
    (h : ∀ i ∈ I, ShiftCap c A (f i)) : ShiftCap c A (∑ i ∈ I, f i) := by
  unfold ShiftCap at *
  erw [map_sum]
  exact Finset.sum_congr rfl h

namespace ShiftRows

variable (R : ShiftRows c)

def col (v : completedHilbert.E) (i : ResponseRetainedRow) : completedHilbert.E :=
  responseRetainedVector (x := base c) completedSectors R.C R.R₀ R.patch R.top R.order v i

/-- Only rows with nonzero projection are tested. -/
def Priced (A : ℝ) (v : completedHilbert.E) : Prop :=
  ∀ i, R.col v i ≠ 0 → r i.2.1 ≤ A

/-- A retained vector has no uncovered part. -/
def Retained (A : ℝ) (v : completedHilbert.E) : Prop :=
  ∃ I : Finset ResponseRetainedRow, (∀ i ∈ I, R.col v i ≠ 0 ∧ r i.2.1 ≤ A) ∧
    ∑ i ∈ I, R.col v i = v

/-- After an ordinary step a retained vector can leave the covering.
Only the active rows can enter the change. -/
def Clear (A : ℝ) (v : completedHilbert.E) : Prop :=
  Supported (base c) v (fun n k σ => ¬ R.low n k σ) ∧ R.Priced A v

variable {R}

theorem retained_of_sum (h : R.Priced A v) (hs : HasSum (R.col v) v) : R.Retained A v := by
  have hf : {i | R.col v i ≠ 0}.Finite :=
    sharp_shift_rows_finite c R.hC R.hR R.patch R.top R.order v A h
  refine ⟨hf.toFinset, fun i hi => ?_, ?_⟩
  · have hne : R.col v i ≠ 0 := hf.mem_toFinset.mp hi
    exact ⟨hne,h i hne⟩
  · exact (hasSum_sum_of_ne_finset_zero fun i hi =>
      not_ne_iff.mp fun hn => hi (hf.mem_toFinset.mpr hn)).unique hs

theorem Retained.mono (h : R.Retained A v) (hAB : A ≤ B) : R.Retained B v := by
  obtain ⟨I, hI, hs⟩ := h
  exact ⟨I,fun i hi => ⟨(hI i hi).1,(hI i hi).2.trans hAB⟩,hs⟩

theorem Clear.sum {ι : Type*} {I : Finset ι} {f : ι → completedHilbert.E}
    (h : ∀ i ∈ I, R.Clear A (f i)) : R.Clear A (∑ i ∈ I, f i) := by
  constructor
  · induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      intro n
      filter_upwards [wave_zero completedSectors n] with k hk σ hσ
      exact (hσ (congrFun hk σ)).elim
    | @insert i I hmem ih =>
      rw [Finset.sum_insert hmem]
      exact seed_add_support (h i (Finset.mem_insert_self ..)).1
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  · intro j hj
    by_contra hprice
    apply hj
    unfold col responseRetainedVector
    erw [map_sum]
    exact Finset.sum_eq_zero fun i hi => not_ne_iff.mp fun hn => hprice ((h i hi).2 j hn)

theorem Clear.mono (h : R.Clear A v) (hAB : A ≤ B) : R.Clear B v :=
  ⟨h.1,fun i hi => (h.2 i hi).trans hAB⟩

/-- No loss in either norm when separating large and small ordinary dyads.
The sum re-enters with the same nonzero rows, even on overlapping tests. -/
theorem part (I : Finset ResponseRetainedRow) (hI : ∀ i ∈ I, R.col v i ≠ 0 ∧ r i.2.1 ≤ A) :
    let u := ∑ i ∈ I, R.col v i
    ‖u‖ ≤ ‖v‖ ∧ R.Retained A u := by
  intro u
  let P := responseRetainedObservable c R.C R.R₀ R.patch
  let E := P.spectral completedSectors
  let e (i : ResponseRetainedRow) := responseRetainedEvent R.top R.order i
  have he (i) : MeasurableSet (e i) := responseRetainedEvent_measurable R.top R.order i
  let G := ⋃ i : I, e i.val
  have hG : MeasurableSet G := MeasurableSet.iUnion fun i : I => he i.val
  have hu : u = E.P G v := by
    have hSum := spectral_hasSum E (fun i : I => e i.val) (fun i => he i.val)
      (fun _ _ h => responseRetainedEvent_apart R.top R.order (fun h' => h (Subtype.ext h'))) v
    have ht := hSum.tsum_eq
    rw [tsum_fintype] at ht
    dsimp only [u]
    rw [← Finset.sum_attach I, Finset.attach_eq_univ]
    exact ht
  have hcol (i : ResponseRetainedRow) (hi : i ∈ I) : R.col u i = R.col v i := by
    change E.P (e i) u = E.P (e i) v
    rw [hu]
    change (E.P (e i) * E.P G) v = _
    rw [← E.inter _ _ (he i) hG, inter_eq_left.mpr
      (subset_iUnion (fun j : I => e j.val) (⟨i,hi⟩ : I))]
  refine ⟨?_, I, ?_, ?_⟩
  · rw [hu]
    exact P.contract completedSectors hG v
  · intro i hi
    rw [hcol i hi]
    exact hI i hi
  · exact Finset.sum_congr rfl hcol

/-- The difference from the identity may keep the retained price or return
to the ordinary price. A single pair of columns serves the full sum. -/
def Change (R : ShiftRows c) (X : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ K ≥ (1 : ℝ), ∀ {A : ℝ}, 1 ≤ A → ∀ v, ShiftCap c A v ∨ R.Clear A v →
    ∃ u z, X v - v = u + z ∧ ShiftCap c (K*A) u ∧ R.Retained (K*A) z ∧
      ‖u‖ ≤ 2*‖v‖ ∧ ‖z‖ ≤ 2*‖v‖

end ShiftRows

end QG.Scalar.Dynamics.Radiation
