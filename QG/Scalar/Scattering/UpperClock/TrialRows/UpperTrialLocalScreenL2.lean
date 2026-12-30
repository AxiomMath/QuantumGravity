import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorCoefficient
import QG.Scalar.Fields.Reconstruction.WaveFourierCut

/-! The actual tapered screen on the Cartesian energy columns. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson.TensorTests
open QG.Scalar.Fields (waveL2Multiplier waveL2Multiplier_ae)
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel
open private trialScreenProject from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

variable {θ : Space3 → ℝ} (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)

include hθ₁ in
private theorem trialLocalScreen_symbol_bound (a d : Component) (k : Space3) :
    ‖(θ k : ℂ) * screenCoordinate d k a‖ ≤ 6 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ₁ k).1]
  exact (mul_le_mul_of_nonneg_left (trial_screenCoordinate_norm_le d a k) (hθ₁ k).1).trans
    (mul_le_of_le_one_left (by norm_num) (hθ₁ k).2)

private def trialScreenEntry (a d : Component) :=
  waveL2Multiplier ((Complex.continuous_ofReal.measurable.comp hθ).mul (measurable_screenCoordinate d a))
    (trialLocalScreen_symbol_bound hθ₁ a d)

local notation "S[" a "," d "]" => trialScreenEntry hθ hθ₁ a d

/-- Apply the actual spin projector with its output taper to the energy
columns without changing the spatial measure. -/
def trialLocalScreenL2 (v : TrialColumnSpace) : TrialColumnSpace :=
  fun a => ∑ d, S[a,d] (v d)

theorem trialLocalScreenL2_ae (v : TrialColumnSpace) :
    ∀ᵐ k ∂volume, ∀ a, trialLocalScreenL2 hθ hθ₁ v a k =
      (θ k : ℂ) * trialScreenProject k (fun d => v d k) a := by
  apply ae_all_iff.mpr
  intro a
  have hm : ∀ᵐ k ∂volume, ∀ d, (S[a,d] (v d)) k =
      ((θ k : ℂ) * screenCoordinate d k a) * v d k :=
    ae_all_iff.mpr fun d => waveL2Multiplier_ae _ _ _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun d => S[a,d] (v d)), hm] with k hk hd
  change trialLocalScreenL2 hθ hθ₁ v a k = _ at hk
  rw [hk, trialScreenProject, Finset.mul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [hd d]; ring

private theorem trialLocalScreenL2_density_integrable (v : TrialColumnSpace) (a : Component) :
    Integrable (fun k => ‖v a k‖ ^ 2) := by
  have hf := Lp.memLp (v a)
  exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.norm).mp hf.norm

/-- The screen and the output taper contract the sum of the squared
physical L² norms. The null momentum contributes zero measure. -/
theorem trialLocalScreenL2_norm_sq (v : TrialColumnSpace) :
    (∑ a, ‖trialLocalScreenL2 hθ hθ₁ v a‖ ^ 2) ≤ ∑ a, ‖v a‖ ^ 2 := by
  let w := trialLocalScreenL2 hθ hθ₁ v
  have h (u : TrialColumnSpace) (a : Component) :
      ‖u a‖^2 = ∫ k, ‖u a k‖^2 := by
    simpa only [Lp.toLp_coeFn] using toLp_norm_sq (Lp.memLp (u a))
  change (∑ a, ‖w a‖ ^ 2) ≤ ∑ a, ‖v a‖ ^ 2
  simp_rw [h]
  rw [← integral_finsetSum _ fun a _ => trialLocalScreenL2_density_integrable w a,
    ← integral_finsetSum _ fun a _ => trialLocalScreenL2_density_integrable v a]
  apply integral_mono_ae
  · exact integrable_finsetSum _ fun a _ => trialLocalScreenL2_density_integrable w a
  · exact integrable_finsetSum _ fun a _ => trialLocalScreenL2_density_integrable v a
  have hn : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := by
    apply ae_iff.mpr
    rw [show {k : Space3 | ¬ k ≠ 0} = {0} by ext k; simp]
    exact measure_singleton 0
  filter_upwards [trialLocalScreenL2_ae hθ hθ₁ v, hn] with k hk hn
  have hθk : ‖(θ k : ℂ)‖ ≤ 1 := (Complex.norm_real _).trans_le
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hθ₁ k).1] using (hθ₁ k).2)
  change ∑ a, ‖trialLocalScreenL2 hθ hθ₁ v a k‖ ^ 2 ≤ ∑ a, ‖v a k‖ ^ 2
  simp_rw [hk, norm_mul, mul_pow, ← Finset.mul_sum]
  refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_).trans
    (trialScreenProject_sum_norm_sq k hn _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hθk 2).trans_eq (one_pow _)

end QG.Scalar.Scattering
