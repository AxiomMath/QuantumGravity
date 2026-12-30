import QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialTest

/-! Quadratic decay of each vacuum-subtracted scaled monomial test. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open QG.Scalar.Laboratory Scattering
open private fieldMonomial from QG.Scalar.Geometry.Dirichlet.ActionSlope
open private coefficientMul coefficientMul_ae rateL2Pair
  from QG.Scalar.Geometry.Dirichlet.MonomialSlope
open private monomial_sup monomial_holder from QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialHolder
open private metric_variation from QG.Scalar.Laboratory.Newton.Flow.NewtonMetricVariation
open private monomial_variation from QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialVariation
open private coefficientValue from QG.Scalar.Geometry.Dirichlet.MonomialSlope

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

private theorem low_linear_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (hf : DifferentiableAt ℝ f 0) (h₀ : f 0 = 0) :
    ∃ M > (0 : ℝ), ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ M * ‖z‖ := by
  obtain ⟨M, hM, h⟩ := hf.isBigO_sub.exists_pos
  exact ⟨M, hM, by simpa only [h₀, sub_zero] using h.bound⟩

private theorem low_pair_rescale {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y →L[ℝ] ℝ) (u : X) (v : Y) {P Q K : ℝ}
    (hP : 0 < P) (hQ : 0 < Q)
    (h : |T (P⁻¹ • u) (Q⁻¹ • v)| ≤ K) : |T u v| ≤ K * P * Q := by
  have hu : P • (P⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
  have hv : Q • (Q⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hQ.ne', one_smul]
  calc
    _ = |T (P • (P⁻¹ • u)) (Q • (Q⁻¹ • v))| := by rw [hu, hv]
    _ = P * Q * |T (P⁻¹ • u) (Q⁻¹ • v)| := by
      simp only [map_smul, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hP, abs_of_pos hQ]
      ring
    _ ≤ P * Q * K := mul_le_mul_of_nonneg_left h (mul_nonneg hP.le hQ.le)
    _ = _ := by ring

private theorem low_rate_normalized (v : Rate) {Q : ℝ} (hQ : 0 < Q)
    (hv : ‖rateValue v‖ ≤ Q) : ‖rateValue (Q⁻¹ • v)‖ ≤ 1 := by
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le)]
  exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hQ.le)).trans_eq (inv_mul_cancel₀ hQ.ne')

private theorem low_monomial_holder (k : ℝ × ScalarCompletion 2) (u v : Rate) (hk : k.1 = 0)
    {P Q K : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hU : ‖scalarDerivativeL6 [] (by simp) k.2‖ ≤ P)
    (hu : MemLp (⇑(rateValue u)) 3 volume) (hK : 0 ≤ K)
    (h₃ : eLpNorm (⇑(rateValue u)) 3 volume ≤ ENNReal.ofReal K)
    (hv : ‖rateValue v‖ ≤ Q) : |rateL2Pair (coefficientMul k u) v| ≤ K * P * Q := by
  apply low_pair_rescale (rateL2Pair.comp (coefficientMul.flip u)) k v hP hQ
  have hU' : ‖scalarDerivativeL6 [] (by simp) (P⁻¹ • k).2‖ ≤ 1 := by
    rw [Prod.smul_snd, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP.le)]
    exact (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hP.le)).trans_eq (inv_mul_cancel₀ hP.ne')
  exact monomial_holder (P⁻¹ • k) u (Q⁻¹ • v) (by simp [hk]) hU' hu hK h₃
    (low_rate_normalized v hQ hv)

private theorem low_monomial_sup (k : ℝ × ScalarCompletion 2) (u v : Rate)
    {P Q K : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hu : ‖rateValue u‖ ≤ P)
    (hv : ‖rateValue v‖ ≤ Q) (hK : 0 ≤ K) (hk : ∀ x, |coefficientValue x k| ≤ K) :
    |rateL2Pair (coefficientMul k u) v| ≤ K * P * Q := by
  apply low_pair_rescale (rateL2Pair.comp (coefficientMul k)) u v hP hQ
  exact monomial_sup k (P⁻¹ • u) (Q⁻¹ • v) (low_rate_normalized u hP hu)
    (low_rate_normalized v hQ hv) hK hk

theorem high_low_monomial (c : Constants) (k : RateIndex × RateIndex) :
    ∃ (a : FieldInput → ℝ) (K : ℝ), AnalyticAt ℝ a 0 ∧ 0 < K ∧
    ∀ᶠ z in 𝓝 0, Integrable (fieldMonomial c k z) ∧
      a z = (∫ x, fieldMonomial c k z x) ∧
      ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
        let V : FieldInput := (coordinates 2 v, 0)
        |fderiv ℝ a z V - fderiv ℝ (fderiv ℝ a) 0 z V| ≤
          K * ‖z‖ ^ 2 * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  obtain ⟨U, hU, hU₀, hRep⟩ := newton_flat_coefficient c k.1 k.2
  let C := fun z => (rateEntry c flatValues k.1 k.2, U z)
  let A := fieldRate c k.1
  let B := fieldRate c k.2
  let a := fun z => rateL2Pair (coefficientMul (C z) (A z)) (B z)
  have hc : AnalyticAt ℝ C 0 := analyticAt_const.prod hU
  have he : ∀ᶠ z in 𝓝 0, ∀ x,
      rateEntry c (fieldValues c z x) k.1 k.2 = coefficientValue x (C z) := hRep
  obtain ⟨ha, hVar⟩ := monomial_variation A B hc
  obtain ⟨K, hK, hMetric⟩ := metric_variation c k.1 k.2 hc he
  obtain ⟨K₁, hK₁, hA⟩ := newton_rate_test c k.1
  obtain ⟨K₂, hK₂, hB⟩ := newton_rate_test c k.2
  let L := scalarDerivativeL6 [] (by simp)
  obtain ⟨M, hM, hUbound⟩ := low_linear_bound
    (L.differentiableAt.comp 0 hU.differentiableAt) (by simp [hU₀])
  let A₀ := ‖rateValue.comp A‖ + 1
  let B₀ := ‖rateValue.comp B‖ + 1
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  let P := K₂ * M * A₀ + K₁ * M * B₀ + K * A₀ * B₀
  refine ⟨a, P, ha, by dsimp only [P]; positivity, ?_⟩
  filter_upwards [hVar, he, hMetric, hUbound] with z hz hEq hC hUbound
  have hp : (fun x => rateValue (coefficientMul (C z) (A z)) x * rateValue (B z) x) =ᵐ[volume]
      fieldMonomial c k z := by
    filter_upwards [coefficientMul_ae (C z) (A z)] with x hx
    rw [fieldMonomial, hEq x, hx]
  refine ⟨((Lp.memLp _).integrable_mul (Lp.memLp _)).congr hp, ?_, ?_⟩
  · change ⟪rateValue (coefficientMul (C z) (A z)), rateValue (B z)⟫_ℝ = _
    rw [L2.inner_def]
    exact integral_congr_ae (by simpa only [Real.inner_apply] using hp)
  intro s hs v hv V
  by_cases hZero : z = 0
  · subst z
    rw [hz V]
    simp
  let t := ‖z‖
  let n := ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖
  have ht : 0 < t := norm_pos_iff.mpr hZero
  have hn : 0 ≤ n := norm_nonneg _
  have h₀ : (C z - C 0).1 = 0 := sub_self _
  have hL : ‖L (C z - C 0).2‖ ≤ M * t := by
    change ‖L (U z - U 0)‖ ≤ _
    rw [hU₀, sub_zero]
    exact hUbound
  have hAz : ‖rateValue (A z)‖ ≤ A₀ * t :=
    ((rateValue.comp A).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le)
  have hBz : ‖rateValue (B z)‖ ≤ B₀ * t :=
    ((rateValue.comp B).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le)
  have t₂ := low_monomial_holder (C z - C 0) (B V) (A z) h₀ (mul_pos hM ht)
    (mul_pos hA₀ ht) hL (hB hs hv).1 (mul_nonneg hK₂.le hn) (hB hs hv).2 hAz
  have t₁ := low_monomial_holder (C z - C 0) (A V) (B z) h₀ (mul_pos hM ht)
    (mul_pos hB₀ ht) hL (hA hs hv).1 (mul_nonneg hK₁.le hn) (hA hs hv).2 hBz
  have t₀ := low_monomial_sup (fderiv ℝ C z V) (A z) (B z) (mul_pos hA₀ ht)
    (mul_pos hB₀ ht) hAz hBz (mul_nonneg hK hn) (hC hs hv)
  rw [hz V]
  calc
    _ ≤ K₂ * n * (M * t) * (A₀ * t) + K₁ * n * (M * t) * (B₀ * t) +
        K * n * (A₀ * t) * (B₀ * t) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t₂ t₁)) t₀)
    _ = _ := by dsimp only [P, t, n]; ring

end QG.Scalar.Fields
