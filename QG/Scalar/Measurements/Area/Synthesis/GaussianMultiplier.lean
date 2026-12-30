import QG.Scalar.Measurements.Area.Synthesis.WhiteLinear

/-! Bounded multiplication in the installed Gaussian representation. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

variable {K : Hilbert}

private theorem multiplier_memLp {φ : (ℕ → ℝ) → ℂ}
    (hm : AEStronglyMeasurable φ Gaussian.law) {C : ℝ}
    (hC : ∀ᵐ y ∂Gaussian.law, ‖φ y‖ ≤ C) (v : Lp ℂ 2 Gaussian.law) :
    MemLp (fun y => φ y * v y) 2 Gaussian.law := by
  apply (Lp.memLp v).of_le_mul (c := C) (hm.mul (Lp.aestronglyMeasurable v))
  filter_upwards [hC] with y hy
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- Multiplication by an essentially bounded function of the white variables,
transported to the original Hilbert space by the installed Segal isometry. -/
def gaussianMultiplier (S : Sectors K) (b : WhiteBasis) (φ : (ℕ → ℝ) → ℂ)
    (hm : AEStronglyMeasurable φ Gaussian.law) {C : ℝ}
    (hC : ∀ᵐ y ∂Gaussian.law, ‖φ y‖ ≤ C) : Op K := by
  let G := S.gaussian b
  let m (v : K.E) := (multiplier_memLp hm hC (G v)).toLp (fun y => φ y * G v y)
  have hm_ae (v : K.E) : ∀ᵐ y ∂Gaussian.law, m v y = φ y * G v y :=
    MemLp.coeFn_toLp _
  let T : K.E →ₗ[ℂ] K.E :=
    { toFun := fun v => G.symm (m v)
      map_add' := fun v w => by
        rw [← map_add]
        apply congrArg G.symm
        apply Lp.ext
        filter_upwards [hm_ae (v + w), hm_ae v, hm_ae w, Lp.coeFn_add (m v) (m w),
          Lp.coeFn_add (G v) (G w)] with y hy hv hw ha hg
        rw [hy, ha, Pi.add_apply, hv, hw]
        rw [map_add G, hg, Pi.add_apply, mul_add]
      map_smul' := fun a v => by
        rw [← map_smul]
        apply congrArg G.symm
        apply Lp.ext
        filter_upwards [hm_ae (a • v), hm_ae v, Lp.coeFn_smul a (m v),
          Lp.coeFn_smul a (G v)] with y hy hv ha hg
        change m (a • v) y = (a • m v) y
        rw [hy, ha, Pi.smul_apply, hv, map_smul G, hg, Pi.smul_apply, mul_smul_comm] }
  exact T.mkContinuous C fun v => by
    change ‖G.symm (m v)‖ ≤ C * ‖v‖
    rw [G.symm.norm_map, ← G.norm_map v]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hm_ae v, hC] with y hy hp
    rw [hy, norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

theorem gaussianMultiplier_apply_ae (S : Sectors K) (b : WhiteBasis) (φ : (ℕ → ℝ) → ℂ)
    (hm : AEStronglyMeasurable φ Gaussian.law) {C : ℝ}
    (hC : ∀ᵐ y ∂Gaussian.law, ‖φ y‖ ≤ C) (v : K.E) :
    ∀ᵐ y ∂Gaussian.law,
      S.gaussian b (gaussianMultiplier S b φ hm hC v) y = φ y * S.gaussian b v y := by
  change ∀ᵐ y ∂Gaussian.law,
    S.gaussian b ((S.gaussian b).symm ((multiplier_memLp hm hC (S.gaussian b v)).toLp
      (fun z => φ z * S.gaussian b v z))) y = _
  rw [(S.gaussian b).apply_symm_apply]
  exact MemLp.coeFn_toLp _

theorem gaussianMultiplier_norm_le (S : Sectors K) (b : WhiteBasis) (φ : (ℕ → ℝ) → ℂ)
    (hm : AEStronglyMeasurable φ Gaussian.law) {C : ℝ} (h₀ : 0 ≤ C)
    (hC : ∀ᵐ y ∂Gaussian.law, ‖φ y‖ ≤ C) :
    ‖gaussianMultiplier S b φ hm hC‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ h₀
  intro v
  rw [← (S.gaussian b).norm_map (gaussianMultiplier S b φ hm hC v),
    ← (S.gaussian b).norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [gaussianMultiplier_apply_ae S b φ hm hC v, hC] with y hy hp
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end QG.Scalar.Measurements.Area.Synthesis
