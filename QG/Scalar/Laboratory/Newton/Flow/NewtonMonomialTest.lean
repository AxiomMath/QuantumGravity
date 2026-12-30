import QG.Scalar.Laboratory.Newton.Flow.NewtonFlatCoefficient
import QG.Scalar.Laboratory.Newton.Flow.NewtonMetricVariation
import QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialVariation
import QG.Scalar.Laboratory.Newton.Flow.NewtonRateTest

/-! Uniform control of each physical rate monomial after subtraction
of its vacuum Hessian. Only the free test is dilated. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open Scattering
open private coefficientValue coefficientMul coefficientMul_ae rateL2Pair
  rateL2Pair_coefficientMul coefficientValue_fderiv fderiv_bilinear_apply
  from QG.Scalar.Geometry.Dirichlet.MonomialSlope
open private monomial_sup monomial_holder coefficient_uniform
  from QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialHolder

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
open private fieldMonomial from QG.Scalar.Geometry.Dirichlet.ActionSlope
open private metric_variation from QG.Scalar.Laboratory.Newton.Flow.NewtonMetricVariation
open private monomial_variation from QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialVariation

local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

private theorem small_rate (A : FieldInput →L[ℝ] Rate) :
    ∀ᶠ z in 𝓝 0, ‖rateValue (A z)‖ ≤ 1 :=
  ((rateValue.comp A).continuous.continuousAt.norm.tendsto.eventually_lt_const
    (by simp : ‖(rateValue.comp A) 0‖ < 1)).mono fun _ h => h.le

private theorem monomial_test (c : Constants) (k : RateIndex × RateIndex) :
    ∃ (a : FieldInput → ℝ) (K : ℝ), AnalyticAt ℝ a 0 ∧ 0 < K ∧
    ∀ᶠ z in 𝓝 0, Integrable (fieldMonomial c k z) ∧
      a z = (∫ x, fieldMonomial c k z x) ∧
      ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
        let V : FieldInput := (coordinates 2 v,0)
        |fderiv ℝ a z V - fderiv ℝ (fderiv ℝ a) 0 z V| ≤
          K * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  obtain ⟨U,hU,hU₀,hRep⟩ := newton_flat_coefficient c k.1 k.2
  let C := fun z => (rateEntry c flatValues k.1 k.2, U z)
  let A := fieldRate c k.1
  let B := fieldRate c k.2
  let a := fun z => rateL2Pair (coefficientMul (C z) (A z)) (B z)
  have hc : AnalyticAt ℝ C 0 := analyticAt_const.prod hU
  have he : ∀ᶠ z in 𝓝 0, ∀ x,
      rateEntry c (fieldValues c z x) k.1 k.2 = coefficientValue x (C z) := hRep
  obtain ⟨ha,hvar⟩ := monomial_variation A B hc
  obtain ⟨K,hK,hmetric⟩ := metric_variation c k.1 k.2 hc he
  obtain ⟨K₁,hK₁,hA⟩ := newton_rate_test c k.1
  obtain ⟨K₂,hK₂,hB⟩ := newton_rate_test c k.2
  let L := scalarDerivativeL6 [] (by simp)
  have hsmall : ∀ᶠ z in 𝓝 0, ‖L (U z)‖ < 1 :=
    (L.continuous.continuousAt.comp hU.continuousAt).norm.tendsto.eventually_lt_const
      (by simp [hU₀])
  refine ⟨a,K₂ + K₁ + K,ha,by positivity,?_⟩
  filter_upwards [hvar,he,hmetric,hsmall,small_rate A,small_rate B] with z hz hEq hM hL h₁ h₂
  have hp : (fun x => rateValue (coefficientMul (C z) (A z)) x * rateValue (B z) x) =ᵐ[volume]
      fieldMonomial c k z := by
    filter_upwards [coefficientMul_ae (C z) (A z)] with x hx
    rw [fieldMonomial,hEq x,hx]
  refine ⟨((Lp.memLp _).integrable_mul (Lp.memLp _)).congr hp,?_,?_⟩
  · change ⟪rateValue (coefficientMul (C z) (A z)),rateValue (B z)⟫_ℝ = _
    rw [L2.inner_def]
    exact integral_congr_ae (by simpa only [Real.inner_apply] using hp)
  intro s hs v hv V
  let n := ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖
  have hn : 0 ≤ n := norm_nonneg _
  have h0 : (C z - C 0).1 = 0 := sub_self _
  have h6 : ‖L (C z - C 0).2‖ ≤ 1 := by
    change ‖L (U z - U 0)‖ ≤ 1
    rw [hU₀,sub_zero]
    exact hL.le
  have t₂ := monomial_holder (C z - C 0) (B V) (A z) h0 h6 (hB hs hv).1
    (mul_nonneg hK₂.le hn) (hB hs hv).2 h₁
  have t₁ := monomial_holder (C z - C 0) (A V) (B z) h0 h6 (hA hs hv).1
    (mul_nonneg hK₁.le hn) (hA hs hv).2 h₂
  have t := monomial_sup (fderiv ℝ C z V) (A z) (B z) h₁ h₂
    (mul_nonneg hK hn) (hM hs hv)
  rw [hz V, add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t₂ t₁)) t)

end QG.Scalar.Laboratory
