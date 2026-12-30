import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsKernel

/-! Path regularity and the lower bound on loss from positive source mass control. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (Barrier Schedule Tag M total prompt)
open QG.Canonical.Aperture
open scoped Topology

namespace QG.Scalar.Barriers

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s} {l : Tag}

theorem aperture_path_slope_bounds (he : 0 < total l) (hM : 0 < M l)
    (hi : Integrable (lightSource b (total l) (prompt l)))
    (hn : ∀ q, 0 ≤ lightSource b (total l) (prompt l) q)
    (hm : (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 1/2)
    {U v : ℝ} (hp : 0 < U-v) :
    DifferentiableAt ℝ (path b l U) v ∧ 1/(U-v) ≤ lossRate b l U v ∧
      lossRate b l U v ≤ (2*total l/M l)*(1/(U-v)) +
        (2/((total l)^(5/2:ℝ)/M l)) * ∫ q, lightSource b (total l) (prompt l) q := by
  let z := (total l)^(5/2:ℝ)/M l
  have hz : 0 < z := div_pos (Real.rpow_pos_of_pos he _) hM
  obtain ⟨d, hd, hl, hu⟩ := aperture_ahead_integral_derivative_bounds hp hz hi hn
  have hlog : HasDerivAt (fun w : ℝ => Real.log ((U-w)/z)) (-(1/(U-v))) v := by
    have h := (((hasDerivAt_id v).const_sub U).div_const z).log (div_pos hp hz).ne'
    change HasDerivAt (fun w : ℝ => Real.log ((U-w)/z)) _ v at h
    have hderiv : (-1/z)/((U-v)/z) = -(1/(U-v)) := by field_simp
    simpa only [id_eq, hderiv] using h
  have hpath : HasDerivAt (path b l U) ((2*total l/M l)*(-(1/(U-v))) + d) v :=
    (hlog.const_mul _).add hd
  refine ⟨hpath.differentiableAt, ?_⟩
  rw [lossRate, hpath.deriv]
  have hub := hu.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  refine ⟨?_, ?_⟩
  · calc
      _ = (2*total l/M l) * (1/(U-v)) - (2/(U-v)) * (total l/M l - 1/2) := by ring
      _ ≤ _ := by linarith
  · change _ ≤ (2*total l/M l)*(1/(U-v)) + (2/z) * _
    linarith

theorem aperture_path_slope (he : 0 < total l) (hM : 0 < M l)
    (hi : Integrable (lightSource b (total l) (prompt l)))
    (hn : ∀ q, 0 ≤ lightSource b (total l) (prompt l) q)
    (hm : (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 1/2)
    {U v : ℝ} (hp : 0 < U-v) :
    DifferentiableAt ℝ (path b l U) v ∧ 1/(U-v) ≤ lossRate b l U v :=
  let h := aperture_path_slope_bounds he hM hi hn hm hp
  ⟨h.1, h.2.1⟩

theorem aperture_path_abs_bound (he : 0 < total l) (hM : 0 < M l)
    (heM : total l / M l ≤ 16/15)
    (hi : Integrable (lightSource b (total l) (prompt l)))
    (hn : ∀ q, 0 ≤ lightSource b (total l) (prompt l) q)
    (hm : (∫ q, lightSource b (total l) (prompt l) q) ≤ total l / M l - 1/2)
    {U v : ℝ} (hp : 0 < U-v) :
    |path b l U v| ≤ 4 * |Real.log ((U-v)/((total l)^(5/2:ℝ)/M l))| + 1 := by
  let z := (total l)^(5/2:ℝ)/M l
  have hz : 0 < z := div_pos (Real.rpow_pos_of_pos he _) hM
  let ρ := lightSource b (total l) (prompt l)
  let L := |Real.log ((U-v)/z)|
  have hL : 0 ≤ L := abs_nonneg _
  have hw : 0 ≤ 2*total l/M l := by positivity
  change |(2*total l/M l)*Real.log ((U-v)/z) +
      ∫ q, (QG.ScalarModel.BH.ahead (U-v) (v-q) - QG.ScalarModel.BH.ahead z (v-q))*ρ q| ≤ 4*L + 1
  have h := aperture_ahead_integral_bound hp hz v hi hn
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hw]
  have hscale : 0 ≤ 2*L + 1 := by positivity
  have hm' : (∫ q, ρ q) ≤ 17/30 := by linarith
  have hmass := mul_le_mul_of_nonneg_left hm' hscale
  have htotal : 2*total l/M l ≤ 32/15 := by rw [mul_div_assoc]; linarith
  change |∫ q, (QG.ScalarModel.BH.ahead (U-v) (v-q) - QG.ScalarModel.BH.ahead z (v-q))*ρ q| ≤
    (2*L+1)*(∫ q, ρ q) at h
  change (2*total l/M l)*L + _ ≤ _
  linarith only [h, hmass, hL, mul_le_mul_of_nonneg_right htotal hL]

end QG.Scalar.Barriers
