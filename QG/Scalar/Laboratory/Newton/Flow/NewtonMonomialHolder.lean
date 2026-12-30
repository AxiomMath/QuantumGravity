import QG.Scalar.Geometry.Dirichlet.MonomialSlope
import QG.Scalar.Geometry.Dirichlet.PerturbHolder

/-! A cubic rate integral with an L³ rate test, and the analogous
metric test with an L∞ coefficient. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open private coefficientValue coefficientMul coefficientMul_ae rateL2Pair
  rateL2Pair_coefficientMul coefficientValue_fderiv fderiv_bilinear_apply
  from QG.Scalar.Geometry.Dirichlet.MonomialSlope

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

private theorem monomial_holder (k : ℝ × ScalarCompletion 2) (u v : Rate)
    (hk : k.1 = 0) (hU : ‖scalarDerivativeL6 [] (by simp) k.2‖ ≤ 1)
    (hu : MemLp (⇑(rateValue u)) 3 volume) {K : ℝ} (hK : 0 ≤ K)
    (h₃ : eLpNorm (⇑(rateValue u)) 3 volume ≤ ENNReal.ofReal K)
    (hv : ‖rateValue v‖ ≤ 1) :
    |rateL2Pair (coefficientMul k u) v| ≤ K := by
  let D := scalarDerivativeL6 [] (by simp) k.2
  have he : ⇑(rateValue (coefficientMul k u)) =ᵐ[volume] ⇑D * ⇑(rateValue u) := by
    filter_upwards [coefficientMul_ae k u, scalarDerivativeBCF_ae_L6 [] (by simp) k.2]
      with x hx hD
    change scalarValue x k.2 = D x at hD
    rw [hx]
    change (k.1 + scalarValue x k.2) * _ = _
    rw [hk, zero_add, hD]
    rfl
  have hu' : lpNorm (⇑(rateValue u)) 3 volume ≤ K := by
    rw [← toReal_eLpNorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₃).trans_eq (ENNReal.toReal_ofReal hK)
  let _ : ENNReal.HolderTriple 6 3 2 := by
    have ht : Real.HolderTriple 6 3 2 := by rw [Real.holderTriple_iff]; norm_num
    simpa using ht.ennrealOfReal
  have hProd : ‖rateValue (coefficientMul k u)‖ ≤ K := by
    rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm]
    have hD' : lpNorm (⇑D) 6 volume ≤ 1 := by rwa [← toReal_eLpNorm, ← Lp.norm_def]
    exact (spatial_lpNorm_mul (Lp.memLp D) hu).trans
      ((mul_le_mul hD' hu' lpNorm_nonneg zero_le_one).trans_eq (one_mul _))
  change |⟪rateValue (coefficientMul k u), rateValue v⟫_ℝ| ≤ K
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hProd)

private theorem monomial_sup (k : ℝ × ScalarCompletion 2) (u v : Rate)
    (hu : ‖rateValue u‖ ≤ 1) (hv : ‖rateValue v‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ x, |coefficientValue x k| ≤ K) :
    |rateL2Pair (coefficientMul k u) v| ≤ K := by
  have hProd : ‖rateValue (coefficientMul k u)‖ ≤ K * ‖rateValue u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coefficientMul_ae k u] with x hx
    rw [hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hk x) (norm_nonneg _)
  change |⟪rateValue (coefficientMul k u), rateValue v⟫_ℝ| ≤ K
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
    (hProd.trans (mul_le_of_le_one_right hK hu)))

private theorem coefficient_uniform {f : FieldInput → Function3} (hf : Coefficient f) :
    ∃ M > (0 : ℝ), ∀ᶠ z in 𝓝 0, ∀ x, |f z x| ≤ M := by
  obtain ⟨d,u,hd,hu,h₀,he⟩ := hf
  let U := scalarDerivativeBCF [] (by simp)
  have h₁ := hd.continuousAt.norm.tendsto.eventually_lt_const (lt_add_one ‖d 0‖)
  have h₂ : ∀ᶠ z in 𝓝 0, ‖U (u z)‖ < 1 :=
    (U.continuous.continuousAt.comp hu.continuousAt).norm.tendsto.eventually_lt_const
      (by simp [h₀])
  refine ⟨‖d 0‖ + 1 + 1, by positivity, ?_⟩
  filter_upwards [he,h₁,h₂] with z hz hdz huz x
  have hx : |scalarValue x (u z)| ≤ 1 := ((U (u z)).norm_coe_le_norm x).trans huz.le
  rw [hz x]
  exact (abs_add_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hdz.le) hx)

end QG.Scalar.Laboratory
