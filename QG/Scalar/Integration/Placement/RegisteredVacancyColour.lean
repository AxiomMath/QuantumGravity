import QG.Scalar.Integration.Placement.RegisteredVacancyGuards
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterPhysicalFloor

/-! The finite readback of an outer colour on the high-leg support. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

theorem outerHiddenBand_measurable (c : Constants) (j : ℕ) :
    MeasurableSet {p : Space3 | frequency c p < (r j ^ 4)⁻¹} :=
  measurableSet_lt (measurable_const.mul continuous_norm.measurable) measurable_const

variable {c : Constants} {v : completedHilbert.E}

/-- The hidden-leg count is zero on high-leg support at every dyadic index. -/
theorem HighLegs.hiddenVacuum (hv : HighLegs c v) (j : ℕ) :
    ((relativeEntry_countBandNumber {p | frequency c p < (r j ^ 4)⁻¹}
        (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1) v = v := by
  let ann := {p : Space3 | frequency c p < (r j ^ 4)⁻¹}
  let N := relativeEntry_countBandNumber ann (outerHiddenBand_measurable c j)
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hCut : (r j ^ 4)⁻¹ ≤ 1 := (inv_le_one₀ (pow_pos (zero_lt_one.trans_le hr) 4)).2
    (one_le_pow₀ hr)
  apply completedSectors.ext
  intro n
  filter_upwards [hv n, N.spectral_event completedSectors (Iio 1) measurableSet_Iio n v]
    with k hk hEvent
  change completedSectors.wave n ((N.spectral completedSectors).P (Iio 1) v) k =
    completedSectors.wave n v k
  rw [hEvent]
  by_cases hzero : completedSectors.wave n v k = 0
  · simp only [hzero, ite_self]
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hzero
  have hout (l : Fin n) : k l ∉ ann :=
    fun hl => (hCut.trans_lt (hk σ hσ l)).not_gt hl
  have hN : N.value n k = 0 := by
    simp [N, relativeEntry_countBandNumber, hout]
  simp only [hN, mem_Iio, zero_lt_one, ite_true]

/-- At the indicated finite cutoff, the common row and both polarized
rows vanish in the literal interval-compressed colour formula. -/
theorem HighLegs.colour_kernel (hv : HighLegs c v)
    (G : Spectrum completedHilbert) (first : ℕ) (stage : ℕ → ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) (d : ℕ)
    (common subtracted : ℕ → Finset ℕ) (B price : ℕ → ℝ)
    (K near middle T : ℕ → Op completedHilbert) (χ χwide : ℕ → ℝ → ℂ)
    (hχ : ∀ j ∈ subtracted d, IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j))
    (hB : ∀ j ∈ subtracted d, 1 ≤ B j)
    (hPrice : ∀ j ∈ subtracted d, 0 ≤ price j)
    (hCommon : ∀ j ∈ common d, ∀ u : completedHilbert.E,
      ((relativeEntry_countBandNumber {p | frequency c p < (r j ^ 4)⁻¹}
          (outerHiddenBand_measurable c j)).spectral completedSectors).P (Iio 1) u = u →
        K j u = 0)
    (hRead : ∀ u : completedHilbert.E, boundedEnergy (base c) d u → finiteCount (base c) d u →
      let E : Spectrum completedHilbert := (base c).F.energy
      let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c first j stage
      let P (j : ℕ) := outerSubtractionProjection completedSectors c first (B j) (price j)
      let R (j : ℕ) (w : completedHilbert.E) :=
        P j (near j (middle j (T j (middle j (near j (P j w))))))
      let w := E.P A u
      Graph G.operator u (E.P A
        ((∑ j ∈ common d, D j (K j (D j w))) +
          ∑ j ∈ subtracted d, (1/2 : ℂ) •
            (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
              E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w))))))
    (hEnergy : boundedEnergy (base c) d v) (hCount : finiteCount (base c) d v) :
    Graph G.operator v 0 := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let w := E.P A v
  let D (j : ℕ) := outerVisibleCarrierProjection completedSectors c first j stage
  let P (j : ℕ) := outerSubtractionProjection completedSectors c first (B j) (price j)
  let R (j : ℕ) (u : completedHilbert.E) :=
    P j (near j (middle j (T j (middle j (near j (P j u))))))
  have hw : HighLegs c w := hv.energyProjection hA
  have hLeft : ∑ j ∈ common d, D j (K j (D j w)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hCommon j hj (D j w) ((hw.visibleProjection first j stage).hiddenVacuum j), map_zero]
  have hRow {j : ℕ} (hj : j ∈ subtracted d) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
      R j (E.bounded g w) = 0 := by
    have hZero : P j (E.bounded g w) = 0 :=
      (hw.energyMultiplier hg).subtractionProjection_eq_zero first (hB j hj) (hPrice j hj)
    simp only [R, hZero, map_zero]
  have hRight : (∑ j ∈ subtracted d, (1/2 : ℂ) •
      (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
        E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w)))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨hNarrow, hWide⟩ := hχ j hj
    have hSquare : IsBoundedBorel (fun e => χ j e * χ j e) := bbMul hNarrow hNarrow
    rw [hRow hj hWide, hRow hj hSquare, (E.bounded (fun e => χ j e * χ j e)).map_zero,
      (E.bounded (χwide j)).map_zero, add_zero, smul_zero]
  have hGraph := hRead v hEnergy hCount
  change Graph G.operator v (E.P A ((∑ j ∈ common d, D j (K j (D j w))) +
    ∑ j ∈ subtracted d, (1/2 : ℂ) •
      (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) w)) +
        E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) w))))) at hGraph
  simpa only [hLeft, hRight, add_zero, (E.P A).map_zero] using hGraph

end QG.Scalar.Integration.RegisteredSplitting
