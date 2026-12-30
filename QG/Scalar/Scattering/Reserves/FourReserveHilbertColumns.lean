import QG.Scalar.Scattering.Reserves.FourReserveCartesianColumns
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Borel Hilbert-space columns in the physical four-leg Cartesian measure. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open Canonical.CellFrame (fibreInner fibrePair)

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ν : Measure Y}

local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
local instance : MeasurableSpace (Lp E 2 ν) := borel _
local instance : BorelSpace (Lp E 2 ν) := ⟨rfl⟩

/-- Package the square-integrable sections of a jointly Borel function. The
zero value on exceptional sections gives a total Borel representative. -/
private def sectionLp (f : X × Y → E) (x : X) : Lp E 2 ν :=
  if h : MemLp (fun y => f (x, y)) 2 ν then h.toLp _ else 0

private theorem measurable_eLpNorm_section [SFinite ν] {f : X × Y → E} (hf : Measurable f) :
    Measurable (fun x => eLpNorm (fun y => f (x, y)) 2 ν) := by
  have hm := ((hf.enorm.pow_const (2 : ℕ)).lintegral_prod_right' (ν := ν))
  convert hm.pow_const (1 / 2 : ℝ) using 1
  funext x
  have hx : Measurable (fun y => f (x,y)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hx.aestronglyMeasurable]
  simp

private theorem measurable_sectionLp [SigmaFinite ν] [MeasurableSpace.CountablyGenerated Y]
    {f : X × Y → E} (hf : Measurable f) : Measurable (sectionLp (ν := ν) f) := by
  classical
  let L := Lp E 2 ν
  let S := {x | eLpNorm (fun y => f (x, y)) 2 ν < ⊤}
  have hS : MeasurableSet S := measurableSet_lt (measurable_eLpNorm_section (ν := ν) hf) measurable_const
  have hdist (g : L) : Measurable (fun x => dist (sectionLp (ν := ν) f x) g) := by
    have hg : Measurable (fun z : X × Y => g z.2) := (Lp.stronglyMeasurable g).measurable.comp measurable_snd
    have hmeas := (measurable_eLpNorm_section (ν := ν) (hf.sub hg)).ennreal_toReal
    have hm : Measurable (fun x => if x ∈ S then
        (eLpNorm (fun y => f (x, y) - g y) 2 ν).toReal else dist (0 : L) g) :=
      hmeas.ite hS measurable_const
    have heq (x : X) : dist (sectionLp (ν := ν) f x) g =
        if x ∈ S then (eLpNorm (fun y => f (x, y) - g y) 2 ν).toReal else dist (0 : L) g := by
      have hiff : x ∈ S ↔ MemLp (fun y => f (x,y)) 2 ν := Iff.rfl
      by_cases hx : x ∈ S
      · have hmem := hiff.mp hx
        rw [ite_eq_left hx, sectionLp, dite_eq_left hmem, Lp.dist_def]
        exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hmem.coeFn_toLp.sub ae_eq_rfl))
      · rw [ite_eq_right hx, sectionLp, dite_eq_right (mt hiff.mpr hx)]
    rw [show (fun x => dist (sectionLp (ν := ν) f x) g) = _ from funext heq]
    exact hm
  let B : Set (Set L) := {U | ∃ (g : L) (r : ℝ), U = Metric.ball g r}
  have hbasis : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨g, r, rfl⟩
      exact Metric.isOpen_ball
    · intro g U hg hU
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU g hg
      exact ⟨Metric.ball g r, ⟨g, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
  change @Measurable _ L _ (borel L) _
  rw [hbasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨g, r, rfl⟩
  exact measurableSet_lt (hdist g) measurable_const

abbrev FourReserveFibreHilbert := Lp (ReserveSpinSpace 4) 2 (volume : Measure (Shell 3))

private def fourReserveCartesianWave (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (z : Space3 × Shell 3) : ReserveSpinSpace 4 :=
  WithLp.toLp 2 (fourReserveCartesianRealColumn c M ϑ j right s odd k z.1 3 z.2)

private theorem measurable_fourReserveCartesianWave (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    Measurable (fourReserveCartesianWave c M ϑ j right s odd k) :=
  (WithLp.measurable_toLp 2 (Spins 4 → ℂ)).comp
    (Measurable.of_eval (measurable_fourReserveCartesianRealColumn c M ϑ j right s odd k 3))

def fourReserveHilbertColumn (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) : FourReserveFibreHilbert :=
  sectionLp (fourReserveCartesianWave c M ϑ j right s odd k) P

theorem measurable_fourReserveHilbertColumn (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
    @Measurable Space3 FourReserveFibreHilbert _ (borel _) (fourReserveHilbertColumn c M ϑ j right s odd k) :=
  measurable_sectionLp (measurable_fourReserveCartesianWave c M ϑ j right s odd k)

theorem ae_fourReserveHilbertColumn_wave (c : Constants) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k : ℕ,
      ⇑(fourReserveHilbertColumn c M ϑ j right s odd k P) =ᵐ[volume]
        fun q => WithLp.toLp 2 (fourReserveCartesianRealColumn c M ϑ j right s odd k P 3 q) := by
  filter_upwards [ae_fourReserveCartesianRealColumn_memLp c M ϑ j right s odd] with P hP hPe k
  have hW : MemLp (fun q => fourReserveCartesianWave c M ϑ j right s odd k (P,q)) 2 volume := by
    have hmeas : Measurable (fun q => fourReserveCartesianWave c M ϑ j right s odd k (P,q)) :=
      (measurable_fourReserveCartesianWave c M ϑ j right s odd k).comp
        (measurable_const.prodMk measurable_id)
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hmeas.aestronglyMeasurable]
    have hInt : Integrable (fun q : Shell 3 =>
        ‖fourReserveCartesianWave c M ϑ j right s odd k (P,q)‖ ^ 2) volume := by
      simp only [PiLp.norm_sq_eq_of_L2]
      exact integrable_finsetSum _ fun i _ => (hP hPe k 3 i).integrable_norm_pow (by decide)
    have hf : ∀ᵐ q : Shell 3 ∂volume,
        0 ≤ ‖fourReserveCartesianWave c M ϑ j right s odd k (P,q)‖ ^ 2 :=
      ae_of_all _ fun _ => sq_nonneg _
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      (hasFiniteIntegral_iff_ofReal hf).mp hInt.2
  simp only [fourReserveHilbertColumn, sectionLp, dite_eq_left hW]
  exact MemLp.coeFn_toLp hW

private theorem fourReserveCartesianRealColumn_other (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3)
    {l : ℕ} (hl : l ≠ 3) (q : Shell l) (i : Spins (l+1)) :
    fourReserveCartesianRealColumn c M ϑ j right s odd k P l q i = 0 := by
  have h : l + 1 ≠ 2 + 2 := by omega
  simp [fourReserveCartesianRealColumn, fourReserveCartesianColumn, reserveSpatialFibreColumn, h]

private theorem ae_fourReserveHilbertColumn_inner (c : Constants) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (left right : Bool) (s t : ℤ) (odd even : Bool) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ k l : ℕ,
      ⟪fourReserveHilbertColumn c M ϑ j left s odd k P,
        fourReserveHilbertColumn c M ϑ j right t even l P⟫_ℂ =
      fibreInner (fourReserveCartesianRealColumn c M ϑ j left s odd k P)
        (fourReserveCartesianRealColumn c M ϑ j right t even l P) := by
  filter_upwards [ae_fourReserveHilbertColumn_wave c M ϑ j left s odd,
    ae_fourReserveHilbertColumn_wave c M ϑ j right t even] with P hL hR hPe k l
  rw [L2.inner_def, fibreInner, tsum_eq_single 3]
  · apply integral_congr_ae
    filter_upwards [hL hPe k, hR hPe l] with q hqL hqR
    rw [hqL, hqR]
    simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  · intro m hm
    simp [fibrePair, fourReserveCartesianRealColumn_other c M ϑ j left s odd k P hm]

/-- The two physical four-leg families in the Hilbert space, on one
conull set for all axial weights, scalar parities and column indices. -/
theorem ae_fourReserveHilbertColumn_orthonormal (c : Constants) (M : UpperMesh)
    (ϑ : Cutoff) (j : ℕ) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∀ right s odd, Orthonormal ℂ (fun k => fourReserveHilbertColumn c M ϑ j right s odd k P)) ∧
      (∀ s t odd even k l, ⟪fourReserveHilbertColumn c M ϑ j false s odd k P,
        fourReserveHilbertColumn c M ϑ j true t even l P⟫_ℂ = 0) := by
  have hSame (right : Bool) (s : ℤ) (odd : Bool) :=
    (ae_fourReserveHilbertColumn_inner c M ϑ j right right s s odd odd).and
      (ae_fourReserveCartesianRealColumn_orthonormal c M ϑ j right s odd)
  have hCross (s t : ℤ) (odd even : Bool) :=
    (ae_fourReserveHilbertColumn_inner c M ϑ j false true s t odd even).and
      (ae_fourReserveCartesianRealColumn_cross_inner_zero c M ϑ j s t odd even)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hSame r s))),
    ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun t => ae_all_iff.mpr
      (fun a => ae_all_iff.mpr (hCross s t a))))] with P hs hc hPe
  constructor
  · intro right s odd
    exact orthonormal_iff_ite.mpr fun k l =>
      ((hs right s odd).1 hPe k l).trans ((hs right s odd).2 hPe k l)
  · intro s t odd even k l
    exact ((hc s t odd even).1 hPe k l).trans ((hc s t odd even).2 hPe k l)

end QG.Scalar.Scattering
