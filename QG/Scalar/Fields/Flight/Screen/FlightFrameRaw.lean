import QG.Scalar.Fields.Flight.Columns.FlightFrameWeighted
import QG.Scalar.Measurements.NullFaces.Operators.FaceFlatFourierDuality
import QG.Scalar.Geometry.Normalization.Vacuum

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_raw (f : Component → 𝓢(Space3, ℂ)) {g z : Amp}
    (hg : Amplitude g) (hz : SmoothEnergy z)
    (he : ∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k))
    {l ε : ℝ} (hl : 1 ≤ l) (hε : 0 ≤ ε)
    (h : ∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖z k a - faceFlatComplexFourier (f a) k‖)^2) ≤ ε^2) :
    let w := fun k : Space3 => (1+‖k‖/l^2)^1
    Amplitude (weightedAmp (g-z) w) ∧
      normAmp (weightedAmp (g-z) w) ≤ Real.sqrt (Fintype.card Component) * ε := by

  intro w
  let F (a : Component) := faceFlatComplexFourier (f a)
  have hzA : Amplitude z := by
    have hzero : xWeight 0 z = z := by
      funext k
      simp only [xWeight, weightedAmp, pow_zero, one_smul]
    have hzeroA : Amplitude (xWeight 0 z) := hz 0
    rwa [hzero] at hzeroA
  have hw : Measurable w := by dsimp only [w]; fun_prop
  have hw₀ (k : Space3) : 0 ≤ w k := by dsimp only [w]; positivity
  have hBracket₁ (k : Space3) : 1 ≤ ScalarModel.bracket k :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hBracket (k : Space3) : ‖k‖ ≤ ScalarModel.bracket k :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hl₂ : 1 ≤ l ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hl 2
  have hW (k : Space3) : |w k| ≤ 2 * ScalarModel.bracket k ^ (1 : ℕ) := by
    rw [abs_of_nonneg (hw₀ k), pow_one]
    change (1 + ‖k‖ / l ^ 2) ^ (1 : ℕ) ≤ _
    rw [pow_one]
    exact (add_le_add le_rfl (div_le_self (norm_nonneg k) hl₂)).trans
      (by linarith only [hBracket₁ k, hBracket k])
  have hzW := (weighted_amplitude_of_X (hz 1) hw hW).1
  have hT : Function.HasTemperateGrowth (ScalarModel.bracket : Space3 → ℝ) := by
    change Function.HasTemperateGrowth (fun k : Space3 => Real.sqrt (1 + ‖k‖ ^ 2))
    simp_rw [Real.sqrt_eq_rpow]
    exact
      Function.hasTemperateGrowth_one_add_norm_sq_rpow Space3 (1/2 : ℝ)
  have hFW (a : Component) : MemLp (fun k => w k • F a k) 2 volume := by
    let V := SchwartzMap.smulLeftCLM ℂ ScalarModel.bracket (F a)
    have hV (k : Space3) : V k = ScalarModel.bracket k • F a k :=
      SchwartzMap.smulLeftCLM_apply_apply hT (F a) k
    refine ((V.memLp 2 volume).const_smul (2 : ℝ)).mono
      (hw.aestronglyMeasurable.smul (F a).continuous.aestronglyMeasurable)
      (.of_forall fun k => ?_)
    change ‖w k • F a k‖ ≤ ‖(2 : ℝ) • V k‖
    simp only [hV, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (zero_le_one.trans (hBracket₁ k)), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hW k) (norm_nonneg _)
  refine flight_frame_weighted (f := fun k a => F a k) hg hzA he hw hε fun a => ?_
  change MemLp (fun k => w k • (F a k - z k a)) 2 volume ∧
    (∫ k, ‖w k • (F a k - z k a)‖ ^ 2) ≤ ε ^ 2
  refine ⟨?_, ?_⟩
  · have hzWa : MemLp (fun k => w k • z k a) 2 volume := hzW.1 a
    have hSub : ((fun k => w k • F a k) - (fun k => w k • z k a)) =
        (fun k => w k • (F a k - z k a)) := funext fun k => (smul_sub _ _ _).symm
    exact hSub ▸ (hFW a).sub hzWa
  · calc
      _ = ∫ k, (w k * ‖z k a - F a k‖) ^ 2 := by
        apply integral_congr_ae
        exact .of_forall fun k => by
          change ‖w k • (F a k - z k a)‖ ^ 2 = (w k * ‖z k a - F a k‖) ^ 2
          rw [norm_smul, Real.norm_of_nonneg (hw₀ k), norm_sub_rev]
      _ ≤ _ := h a

end QG.Scalar.Fields
