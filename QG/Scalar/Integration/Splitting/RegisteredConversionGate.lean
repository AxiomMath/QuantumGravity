import QG.Scalar.Integration.Placement.RegisteredVacancyGuards

/-! The original scalar conversion gate on the completed physical sectors. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredConversionGate

open ScalarModel ScalarModel.BH Boson Fields Scattering RegisteredSplitting
open Scattering.RadialRegistration (base)
open private outerSmallSquare_measurable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false

private theorem frequency_measurable (c : Constants) : Measurable (frequency c) :=
  measurable_const.mul continuous_norm.measurable

/-- The count includes every leg at or above the high frequency edge. -/
def highLegCount (c : Constants) (B : ℝ) : ShellObservable ℝ :=
  relativeEntry_countBandNumber {p | B ^ (-(1 / 8) : ℝ) ≤ frequency c p}
    (measurableSet_le measurable_const (frequency_measurable c))

theorem highLegCount_value (c : Constants) (B : ℝ) {n : ℕ} (k : Shell n) :
    (highLegCount c B).value n k =
      ∑ i : Fin n, if B ^ (-(1 / 8) : ℝ) ≤ frequency c (k i) then 1 else 0 := rfl

/-- The count, small square and frequency gap in the physical conversion gate.
The gap is imposed on all legs, including spectators. -/
def eligible (c : Constants) (B price : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  5 ≤ n ∧ (n : ℝ) ≤ B ^ (4 : ℕ) ∧
    (highLegCount c B).value n k ≤ B ^ (1 / 32 : ℝ) ∧
    price < outerSmallSquare c B k ∧
    ∀ i : Fin n, frequency c (k i) ≤ B ^ (-(1 / 2) : ℝ) ∨
      B ^ (-(1 / 8) : ℝ) ≤ frequency c (k i)

theorem eligible_measurable (c : Constants) (B price : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | eligible c B price k} := by
  have hGap : MeasurableSet {k : Shell n | ∀ i : Fin n,
      frequency c (k i) ≤ B ^ (-(1 / 2) : ℝ) ∨
      B ^ (-(1 / 8) : ℝ) ≤ frequency c (k i)} := by
    simp only [Set.ofPred_forall, Set.ofPred_or]
    exact MeasurableSet.iInter fun i =>
      let hf := (frequency_measurable c).comp (measurable_pi_apply i)
      (measurableSet_le hf measurable_const).union (measurableSet_le measurable_const hf)
  simp only [eligible, Set.ofPred_and]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_le ((highLegCount c B).measurable n) measurable_const).inter
      ((measurableSet_lt measurable_const (outerSmallSquare_measurable c B n)).inter hGap)))

private theorem eligible_perm (c : Constants) (B price : ℝ) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (k : Shell n) :
    eligible c B price (k ∘ π) ↔ eligible c B price k := by
  have hSquare : outerSmallSquare c B (k ∘ π) = outerSmallSquare c B k :=
    Equiv.sum_comp π fun i =>
      if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then frequency c (k i)^2 else 0
  have hGap :
      (∀ i : Fin n, frequency c ((k ∘ π) i) ≤ B ^ (-(1 / 2) : ℝ) ∨
        B ^ (-(1 / 8) : ℝ) ≤ frequency c ((k ∘ π) i)) ↔
      (∀ i : Fin n, frequency c (k i) ≤ B ^ (-(1 / 2) : ℝ) ∨
        B ^ (-(1 / 8) : ℝ) ≤ frequency c (k i)) := by
    constructor
    · intro h i
      obtain ⟨l, rfl⟩ := π.surjective i
      exact h l
    · exact fun h i => h (π i)
  simp only [eligible, (highLegCount c B).perm n π k, hSquare, hGap]

private def observable (c : Constants) (B price : ℝ) : ShellObservable ℝ where
  value _ k := if eligible c B price k then 1 else 0
  measurable n := measurable_const.ite (eligible_measurable c B price n) measurable_const
  perm _ π k := by simp only [eligible_perm c B price π k]

/-- The completed-sector projection (P'_B). -/
def gate (c : Constants) (B price : ℝ) : Op completedHilbert :=
  ((observable c B price).spectral completedSectors).P {1}

theorem gate_project (c : Constants) (B price : ℝ) : Body.project (gate c B price) := by
  let E := (observable c B price).spectral completedSectors
  have h : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  exact ⟨E.symm _ h, (E.inter _ _ h h).symm.trans (congrArg E.P (inter_self _))⟩

/-- The exact gate multiplier in the original physical shell coordinates. -/
theorem gate_wave (c : Constants) (B price : ℝ) (n : ℕ) (v : completedHilbert.E) :
    ∀ᵐ k ∂volume, completedSectors.wave n (gate c B price v) k =
      if eligible c B price k then completedSectors.wave n v k else 0 := by
  filter_upwards [(observable c B price).spectral_event completedSectors {1}
    (measurableSet_singleton 1) n v] with k hk
  refine hk.trans ?_
  by_cases h : eligible c B price k <;> simp [observable, h]

/-- The original gate kills every vector supported on counts at most four. -/
theorem gate_zero_of_finiteCount {c : Constants} (B price : ℝ) {v : completedHilbert.E}
    (hv : finiteCount (base c) 4 v) : gate c B price v = 0 := by
  apply completedSectors.ext
  intro n
  by_cases hn : n ≤ 4
  · filter_upwards [gate_wave c B price n v, wave_zero completedSectors n] with k hcut hzero
    have hOutside : ¬eligible c B price k := fun h => (by omega : ¬5 ≤ n) h.1
    change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hzero
    rw [hcut, ite_eq_right hOutside, hzero]
  · have hvn := (finiteCount_iff (x := base c) 4 v).mp hv n (lt_of_not_ge hn)
    change completedSectors.wave n v =ᵐ[volume] 0 at hvn
    filter_upwards [gate_wave c B price n v, wave_zero completedSectors n, hvn] with k hcut hzero hk
    change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hzero
    change completedSectors.wave n v k = (0 : Spins n → ℂ) at hk
    rw [hcut, hzero, hk, ite_self]

/-- High-leg columns have zero small square and fail the strict square test. -/
theorem gate_zero_of_highLegs {c : Constants} {B price : ℝ} {v : completedHilbert.E}
    (hB : 1 ≤ B) (hPrice : 0 ≤ price) (hv : HighLegs c v) : gate c B price v = 0 := by
  apply completedSectors.ext
  intro n
  filter_upwards [gate_wave c B price n v, wave_zero completedSectors n, hv n] with k hcut hzero hk
  change completedSectors.wave n 0 k = (0 : Spins n → ℂ) at hzero
  rw [hcut, hzero]
  by_cases he : eligible c B price k
  · rw [ite_eq_left he]
    funext σ
    by_contra hσ
    have hSquare := he.2.2.2.1
    rw [outerSmallSquare_eq_zero_of_highLegs hB (hk σ hσ)] at hSquare
    exact (not_lt_of_ge hPrice) hSquare
  · exact ite_eq_right he

end QG.Scalar.Integration.RegisteredConversionGate
