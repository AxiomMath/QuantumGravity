import QG.Scalar.Geometry.Dirichlet.Plancherel
import QG.Canonical.EnergyLabels

/-! Pair the reconstructed inverse transform with real Schwartz tests. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

theorem position_vectorField (g : Amp) (i : Component) :
    position (vectorField g) i = velocity g i := by
  funext x
  unfold position velocity inverseReal
  congr 2
  apply integral_congr_ae
  have hzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hzero] with k hk
  congr 1
  have hn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  simp only [vectorField, realMate, norm_neg, map_mul, map_neg, Complex.conj_I,
    neg_neg, Complex.conj_ofReal, Complex.ofReal_mul]
  field_simp [hn]
  ring

private theorem test_transform_conj (q : Test) (k : Space3) :
    conj (transform q k) = ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
      ∫ x, cis ⟪k,x⟫_ℝ * (q x : ℂ) := by
  unfold transform
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [cis, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]

theorem test_transform_neg (q : Test) (k : Space3) :
    transform q (-k) = conj (transform q k) := by
  rw [test_transform_conj]
  simp only [transform, inner_neg_left, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, cis]

theorem inverseReal_test_pair {f : Space3 → ℂ} (hf : Integrable f) (q : Test) :
    (∫ x, inverseReal f x * q x) = (∫ k, f k * conj (transform q k)).re := by
  let d : ℝ := (2 * Real.pi) ^ (-3/2 : ℝ)
  let K : Space3 → Space3 → ℂ := fun k x => cis ⟪k,x⟫_ℝ * f k * (q x : ℂ)
  have hq : Integrable (fun x => q x) := q.integrable
  have hcis : Continuous (fun p : Space3 × Space3 => cis ⟪p.1,p.2⟫_ℝ) := by
    unfold cis
    fun_prop
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine (hf.norm.mul_prod hq.norm).mono'
      ((hcis.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
        ((Complex.continuous_ofReal.comp q.continuous).comp continuous_snd).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
        change ‖cis ⟪p.1,p.2⟫_ℝ * f p.1 * (q p.2 : ℂ)‖ ≤ ‖f p.1‖ * ‖q p.2‖
        rw [norm_mul, norm_mul, Complex.norm_real, cis,
          Complex.norm_exp_I_mul_ofReal, one_mul]
  have hleft (x : Space3) : inverseReal f x * q x = d * (∫ k, K k x).re := by
    change d * (∫ k, cis ⟪k,x⟫_ℝ * f k).re * q x = d * (∫ k, K k x).re
    simp_rw [K, integral_mul_const, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, mul_assoc]
  have hright (k : Space3) : f k * conj (transform q k) = (d : ℂ) * ∫ x, K k x := by
    rw [test_transform_conj, mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by unfold K; ring
  simp_rw [hleft, hright, integral_const_mul]
  have hre : (∫ x, (∫ k, K k x).re) = (∫ x, ∫ k, K k x).re := by
    simpa only [RCLike.re_eq_complex_re, Function.uncurry] using
      (integral_re (𝕜 := ℂ) hK.integral_prod_right)
  rw [hre, ← integral_integral_swap hK]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end QG.Scalar.Geometry.Dirichlet
