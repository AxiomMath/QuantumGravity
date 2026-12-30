import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeCut

/-! The commuted columns of the exact rescaled Sobolev norm as bounded
operators on the original Fourier cutoff. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem rescaledCutSymbol_memLp (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ) :
    MemLp ((cylinderCutSet n).indicator (fun p => ∏ j, cylinderEnvelopeEnergySymbol ε (I j) p))
      ∞ phaseFrequencyMeasure := by
  let R := Real.sqrt (1 + (n : ℝ)^2 + ε^2 * (n : ℝ)^2)
  have hm := Finset.measurable_prod Finset.univ fun j _ =>
    cylinderEnvelopeEnergySymbol_measurable ε (I j)
  apply memLp_top_of_bound (hm.indicator (cylinderCutSet_measurable n)).aestronglyMeasurable (R^d)
  refine Eventually.of_forall fun p => ?_
  by_cases hp : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hp, norm_prod]
    have hl : |(p.1 : ℝ)| ≤ n := hp.1
    have hξ : ‖p.2‖ ≤ n := by simpa [mem_closedBall, dist_eq_norm] using hp.2
    have hl₂ : (p.1 : ℝ)^2 ≤ (n : ℝ)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2
    have hξ₂ := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    have hsingle (j : Fin d) : ‖cylinderEnvelopeEnergySymbol ε (I j) p‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity)]
      calc
        _ ≤ ∑ i : Option Index, ‖cylinderEnvelopeEnergySymbol ε i p‖^2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (I j))
        _ = 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2 := sum_norm_sq_cylinderEnvelopeEnergySymbol ε p
        _ ≤ _ := by linarith only [hl₂,mul_le_mul_of_nonneg_left hξ₂ (sq_nonneg ε)]
    simpa only [Finset.prod_const,Fintype.card_fin,Finset.card_univ] using
      Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d))) (fun j _ => norm_nonneg
        (cylinderEnvelopeEnergySymbol ε (I j) p)) (fun j _ => hsingle j)
  · rw [indicator_of_notMem hp,norm_zero]
    exact pow_nonneg (Real.sqrt_nonneg _) _

/-- One derivative word in the exact rescaled cylindrical energy. The
identity symbol is included, so the sum uses all words of fixed length. -/
def cylinderRescaledCutJet (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  ((ContinuousLinearMap.mul ℂ ℂ).holderL phaseFrequencyMeasure ∞ 2 2)
    ((rescaledCutSymbol_memLp ε I n).toLp _)

theorem cylinderRescaledCutJet_ae (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ)
    (v : CylinderL2) :
    ⇑(cylinderRescaledCutJet ε I n v) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (fun p =>
        cylinderEnvelopeDifferentiated ε I (fun l ξ => v (l,ξ)) p.1 p.2) := by
  let h := rescaledCutSymbol_memLp ε I n
  filter_upwards [((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (h.toLp _) v),h.coeFn_toLp]
    with p hv hp
  change (cylinderRescaledCutJet ε I n v) p = (h.toLp _) p * v p at hv
  rw [hv,hp]
  by_cases hn : p ∈ cylinderCutSet n <;> simp [hn,cylinderEnvelopeDifferentiated]

theorem cylinderRescaledCutJet_cut (ε : ℝ) {d : ℕ} (I : Fin d → Option Index) (n : ℕ)
    (v : CylinderL2) :
    cylinderRescaledCutJet ε I n (cylinderCut n v) = cylinderCut n (cylinderRescaledCutJet ε I n v) := by
  apply Lp.ext
  filter_upwards [cylinderRescaledCutJet_ae ε I n (cylinderCut n v),cylinderCut_ae n v,
    cylinderCut_ae n (cylinderRescaledCutJet ε I n v),cylinderRescaledCutJet_ae ε I n v] with p h₁ h₂ h₃ h₄
  by_cases hp : p ∈ cylinderCutSet n <;> simp [h₁,h₂,h₃,h₄,hp,cylinderEnvelopeDifferentiated]

theorem cylinderRescaledCutJet_cutDerivative (ε : ℝ) {d : ℕ} (I : Fin d → Option Index)
    (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    cylinderRescaledCutJet ε I n (cylinderCutDerivative Q n i v) =
      cylinderCutDerivative Q n i (cylinderRescaledCutJet ε I n v) := by
  apply Lp.ext
  filter_upwards [cylinderRescaledCutJet_ae ε I n (cylinderCutDerivative Q n i v),
    cylinderCutDerivative_ae Q n i (cylinderRescaledCutJet ε I n v),
    cylinderRescaledCutJet_ae ε I n v,cylinderCutDerivative_ae Q n i v] with p h₁ h₂ h₃ h₄
  by_cases hp : p ∈ cylinderCutSet n
  · simp only [h₁,h₂,h₃,h₄,indicator_of_mem hp,cylinderEnvelopeDifferentiated]
    ring
  · simp only [h₁,h₂,indicator_of_notMem hp]


open private eLpNorm_cylinderRescaledMode_sq_eq_frequency_jets from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

/-- The squares of the projected commuted columns sum to the actual
rescaled Sobolev norm of the projected input. -/
theorem sum_enorm_sq_cylinderRescaledCutJet (ε : ℝ) (n r : ℕ) (v : CylinderL2) :
    (∑ I : Fin (2*r) → Option Index, ‖cylinderRescaledCutJet ε I n v‖ₑ^2) =
      eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure ^ 2 := by
  let w := cylinderCut n v
  have hf (l : ℤ) : Measurable (fun ξ : Space3 => w (l,ξ)) :=
    (Lp.stronglyMeasurable w).measurable.comp (measurable_const.prodMk measurable_id)
  rw [eLpNorm_cylinderRescaledMode_sq_eq_frequency_jets ε r hf]
  apply Finset.sum_congr rfl
  intro I _
  rw [Lp.enorm_def]
  refine congrArg (·^2) (eLpNorm_congr_ae ?_)
  filter_upwards [cylinderRescaledCutJet_ae ε I n v,cylinderCut_ae n v] with p hI hw
  change w p = _ at hw
  rw [hI]
  change (cylinderCutSet n).indicator
    (fun p => (∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * v p) p =
      (∏ j, cylinderEnvelopeEnergySymbol ε (I j) p) * w p
  by_cases hp : p ∈ cylinderCutSet n
  · rw [indicator_of_mem hp, hw, indicator_of_mem hp]
  · rw [indicator_of_notMem hp, hw, indicator_of_notMem hp, mul_zero]

end QG.Scalar.Geometry.AuxiliaryPrice
