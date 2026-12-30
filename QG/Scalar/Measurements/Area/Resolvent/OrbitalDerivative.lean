import QG.Scalar.Measurements.Area.Resolvent.OrbitalEnergy

/-! Uniform logit derivative estimates across the angular modes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private radius radius_leftInverse from QG.Scalar.Measurements.Area.Resolvent.Logit
open private interiorPullback_integral from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGram
open private areaInteriorLogitProfile_domain areaOrbit_band areaOrbit_deriv_zero
  areaMonopoleLogitShift_support areaOrbit_shift_deriv
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private interiorJacobian_pos from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGram
open private compact_deriv_sq_integrable iterate_support
  from QG.Scalar.Measurements.Area.Resolvent.Logit
open private LineData.derivMem from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private orbitLineData from QG.Scalar.Measurements.Area.Resolvent.OrbitalEnergy

/-- One compact logit support works across the entire angular list. -/
theorem modeLogitTest_uniform_support {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    ∃ R : ℝ, ∀ j u, R < |u| → (modeLogitTest hY j).1 u = 0 := by
  obtain ⟨K,hK,hKI,hS⟩ := hY.1
  let l (r : ℝ) := Real.log ((r-I.A)/(I.B-r))
  have hc : ContinuousOn l K := by
    have hn : ContinuousOn (fun r : ℝ => r-I.A) K := (continuous_id.sub continuous_const).continuousOn
    have hd : ContinuousOn (fun r : ℝ => I.B-r) K := (continuous_const.sub continuous_id).continuousOn
    exact (hn.div hd (fun r hr => (sub_pos.mpr (hKI hr).2).ne')).log
      (fun r hr => (div_pos (sub_pos.mpr (hKI hr).1) (sub_pos.mpr (hKI hr).2)).ne')
  obtain ⟨R,hR⟩ := (hK.image_of_continuousOn hc).bddAbove_image continuous_abs.continuousOn
  refine ⟨R, fun j u hu => ?_⟩
  change Y j (radius I u) = 0
  by_contra hn
  have hmem := hS j (subset_tsupport _ hn)
  have hcoord : l (radius I u) = u := radius_leftInverse I u
  exact (not_le_of_gt hu) (hR ⟨u, ⟨radius I u,hmem,hcoord⟩, rfl⟩)

private theorem smoothList_degree_weight {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    smoothList (fun j r => ((j.degree : ℝ)+1)*Y j r) I.range := by
  obtain ⟨K,hK,hKI,hS⟩ := hY.1
  refine ⟨⟨K,hK,hKI,fun j => ?_⟩, fun j n => ?_, fun n m => ?_⟩
  · apply closure_minimal _ hK.isClosed
    intro r hr
    change ((j.degree : ℝ)+1)*Y j r ≠ 0 at hr
    exact hS j (subset_tsupport _ fun hn => hr (by rw [hn,mul_zero]))
  · have h : ContDiff ℝ (n : WithTop ℕ∞) (Y j) := hY.2.1 j n
    exact contDiff_const.mul h
  · simp only [iteratedDeriv_const_mul_field]
    convert hY.2.2 n (m+2) using 6
    rw [mul_pow, pow_add]
    ring

/-- The linear degree loss of the Cayley product is square summable
against every original logit derivative order. -/
theorem modeLogitTest_angular_derivative_summable {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (n : ℕ) :
    Summable (fun j => (2*(j.degree : ℝ)+1)^2 *
      ∫ u, (iteratedDeriv n (modeLogitTest hY j).1 u)^2) := by
  let w (j : ModeIndex) : ℝ := (j.degree : ℝ)+1
  let Z (j : ModeIndex) (r : ℝ) := w j * Y j r
  have hZ : smoothList Z I.range := smoothList_degree_weight hY
  have hq (j : ModeIndex) : (modeLogitTest hZ j).1 = fun u => w j * (modeLogitTest hY j).1 u := rfl
  have hs := modeLogitTest_derivative_summable hZ n
  simp_rw [hq, iteratedDeriv_const_mul_field, mul_pow, integral_const_mul] at hs
  refine (hs.mul_left 4).of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  dsimp only [w]
  nlinarith [Nat.cast_nonneg (α := ℝ) j.degree]

private theorem interior_invJacobian_bound (I : Band) (u : ℝ) :
    (areaLogitJacobian I.A I.B 1 u)⁻¹ ≤ 4 * Real.exp |u| / (I.B-I.A) := by
  have hI := sub_pos.mpr (areaOrbit_band I)
  have hE := Real.exp_pos u
  have hsum : 1 + Real.exp u ≠ 0 := by positivity
  have hJac : (areaLogitJacobian I.A I.B 1 u)⁻¹ =
      (Real.exp u + 2 + Real.exp (-u)) / (I.B-I.A) := by
    unfold areaLogitJacobian
    rw [one_mul, Real.exp_neg]
    field_simp [hI.ne', hE.ne', hsum]
    ring
  rw [hJac]
  apply div_le_div_of_nonneg_right _ hI.le
  linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u),
    Real.one_le_exp (abs_nonneg u)]

private theorem interior_derivative_bound (I : Band) (q : AreaMonopoleLogitTest)
    {R : ℝ} (hR : ∀ u, R < |u| → q.1 u = 0) :
    (∫ r, (deriv (areaInteriorLogitProfile I.A I.B q.1) r)^2) ≤
      (4 * Real.exp R / (I.B-I.A)) * ∫ u, (deriv q.1 u)^2 := by
  let F := areaInteriorLogitProfile I.A I.B q.1
  let J (u : ℝ) := areaLogitJacobian I.A I.B 1 u
  let W := 4 * Real.exp R / (I.B-I.A)
  obtain ⟨_,hKI,hS,hSmooth⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) q.2.2 hR
  have hQ := compact_deriv_sq_integrable q.2.2 q.2.1 1
  simp only [iteratedDeriv_one] at hQ
  have hOn : (∫ r, (deriv F r)^2) = ∫ r in Ioo I.A I.B, (deriv F r)^2 := by
    symm
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      by_cases hr : r ∈ Ioo I.A I.B
      · rw [indicator_of_mem hr]
      · rw [indicator_of_notMem hr]
        change 0 = (deriv F r)^2
        rw [show deriv F r = 0 from not_not.mp
          (fun hn => hr (hKI (hS (tsupport_deriv_subset (subset_tsupport _ hn))))), zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hDeriv (u : ℝ) : deriv F (radius I u) * J u = deriv q.1 u := by
    have he : F ∘ radius I = q.1 := funext (areaInteriorLogitProfile_pullback (areaOrbit_band I) q.1)
    change deriv F (radius I u) * _ = _
    have hh := (((hSmooth.differentiable (by simp) (radius I u)).hasDerivAt).comp u
      (areaLogitRadius_deriv I.A I.B 1 u (by positivity))).deriv
    rw [he] at hh
    exact hh.symm
  rw [hOn, interiorPullback_integral (areaOrbit_band I)]
  change (∫ u, J u * (deriv F (radius I u))^2) ≤ W * ∫ u, (deriv q.1 u)^2
  have hEq (u : ℝ) : J u * (deriv F (radius I u))^2 = (J u)⁻¹ * (deriv q.1 u)^2 := by
    rw [← hDeriv, mul_pow]
    field_simp [(interiorJacobian_pos (areaOrbit_band I) u).ne']
  simp_rw [hEq]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun u => by dsimp [J]; positivity [interiorJacobian_pos (areaOrbit_band I) u])
    (hQ.const_mul W) (ae_of_all _ fun u => ?_)
  change (J u)⁻¹ * (deriv q.1 u)^2 ≤ W * (deriv q.1 u)^2
  by_cases hu : R < |u|
  · rw [areaOrbit_deriv_zero hR hu, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, mul_zero]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (interior_invJacobian_bound I u).trans (by
      unfold W
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_not_gt hu)) (by norm_num))
        (sub_nonneg.mpr (areaOrbit_band I).le))

/-- On either side the signed-line derivative square has the same
uniform exponential majorant in modular time. -/
theorem orbitLine_derivative_bound (I : Band) (q : AreaMonopoleLogitTest)
    {R : ℝ} (hR : ∀ u, R < |u| → q.1 u = 0) (side : Bool) (r : ℝ) :
    (∫ x, (deriv (chiralOrbitTimeProfile I q.1 (some (side,r))) x)^2) ≤
      (4 * Real.exp (R+2*Real.pi*|r|) / (I.B-I.A)) * ∫ u, (deriv q.1 u)^2 := by
  let τ := 2 * Real.pi * r
  have hτ : |τ| = 2 * Real.pi * |r| := by
    dsimp only [τ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hS : (∫ u, (deriv (shiftLogitTest q r).1 u)^2) = ∫ u, (deriv q.1 u)^2 := by
    change (∫ u, (deriv (areaMonopoleLogitShift q.1 r) u)^2) = _
    simp_rw [areaOrbit_shift_deriv (q.2.2.differentiable (by simp))]
    exact (measurePreserving_add_right volume τ).integral_comp (measurableEmbedding_addRight τ)
      (fun u => (deriv q.1 u)^2)
  cases side
  · have h := interior_derivative_bound I (shiftLogitTest q r) (areaMonopoleLogitShift_support hR r)
    rw [hS, hτ] at h
    exact h
  · have h := areaReflectedLogitProfile_shift_energy (areaOrbit_band I)
      (q.2.2.of_le (by simp)) R τ (fun _ hu => areaOrbit_deriv_zero hR hu)
    have hQ := compact_deriv_sq_integrable q.2.2 q.2.1 1
    let f := chiralOrbitTimeProfile I q.1 (some (true,r))
    have hi : Integrable (fun u => (deriv f u)^2) := LineData.derivMem (orbitLineData I q _)
      |>.integrable_sq
    have hDen : 0 ≤ I.B-I.A := sub_nonneg.mpr (areaOrbit_band I).le
    change (∫⁻ u, ENNReal.ofReal (deriv f u ^ 2)) ≤
      ENNReal.ofReal (2 * Real.exp (R+|τ|)/(I.B-I.A)) * ∫⁻ u, ENNReal.ofReal (deriv q.1 u ^ 2) at h
    simp only [iteratedDeriv_one] at hQ
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hQ (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at h
    rw [← hτ]
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h).trans (by gcongr; norm_num)

end QG.Scalar.Measurements.Area.Resolvent
