import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenL2

/-! The whole screened, translated localization is a contraction in
the summed squared energy norm. -/

noncomputable section
open MeasureTheory Set Filter

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Scalar.Fields (waveL2Multiplier waveL2Multiplier_ae waveL2Multiplier_norm)
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hG : ∀ y, |g y| ≤ 1)
variable (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
variable (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) (b : Space3)

private def trialLocalInputTaper :=
  waveL2Multiplier (Complex.continuous_ofReal.measurable.comp hθ) (fun k =>
    (Complex.norm_real (θ k)).trans_le (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hθ₁ k).1] using (hθ₁ k).2))

local notation "B" => trialLocalInputTaper hθ hθ₁

/-- Use the original Fourier measure, both frequency tapers and the
translated position window, with the same tensor projection. -/
def trialLocalHilbert (v : TrialColumnSpace) : TrialColumnSpace :=
  trialLocalScreenL2 hθ' hθ'₁ (fun d => trialLocalScalarWindow hg hG b (B (v d)))

/-- The contractive factorization is sharp in the physical sum of the
squared scalar and tensor component norms. -/
theorem trialLocalHilbert_norm_sq (v : TrialColumnSpace) :
    (∑ a, ‖trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b v a‖^2) ≤ ∑ a, ‖v a‖^2 := by
  refine (trialLocalScreenL2_norm_sq hθ' hθ'₁ _).trans ?_
  apply Finset.sum_le_sum
  intro d _
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (trialLocalScalarWindow_norm hg hG b (B (v d))).trans ?_
  exact ((B).le_opNorm (v d)).trans (by
    have hB : ‖B‖ ≤ 1 := waveL2Multiplier_norm _ _
    exact (mul_le_mul_of_nonneg_right hB (norm_nonneg (v d))).trans_eq (one_mul _))

/-- The contraction realizes the original integral kernel on any
incoming L² column with integrable tapered components. -/
theorem trialLocalHilbert_ae (hgi : Integrable g) (v : TrialColumnSpace)
    (hi : ∀ d, Integrable (fun k => (θ k : ℂ) * v d k)) :
    ∀ᵐ k ∂volume, ∀ a, trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b v a k =
      trialLocalizedWave g θ θ' b (fun p d => v d p) k a := by
  let u (d : Component) := trialLocalScalarWindow hg hG b (B (v d))
  have h₀ (d : Component) : ∀ᵐ p ∂volume, u d p =
      ∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * v d k) := by
    have hT : ⇑(B (v d)) =ᵐ[volume] fun k => (θ k : ℂ) * v d k :=
      waveL2Multiplier_ae _ _ (v d)
    have hT₂ := (memLp_congr_ae hT).mp (Lp.memLp (B (v d)))
    have hRep : B (v d) = hT₂.toLp _ := Lp.ext (hT.trans hT₂.coeFn_toLp.symm)
    have hm : Measurable (fun k => (θ k : ℂ) * v d k) :=
      (Complex.continuous_ofReal.measurable.comp hθ).mul (Lp.stronglyMeasurable _).measurable
    unfold u
    rw [hRep]
    exact trialLocalScalarWindow_ae hg hG b (hi d) hm hT₂ hgi
  filter_upwards [trialLocalScreenL2_ae hθ' hθ'₁ u, ae_all_iff.mpr h₀] with k hk hu a
  change trialLocalScreenL2 hθ' hθ'₁ u a k = _
  rw [hk a, trialScreenProject, trialLocalizedWave, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [hu d]; ring

end QG.Scalar.Scattering
