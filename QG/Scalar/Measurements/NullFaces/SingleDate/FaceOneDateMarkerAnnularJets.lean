import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRecoilCutoffs
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardPackedJets

/-! Uniform Cartesian derivatives of each original copy-false annular
leg, after the comoving momentum rescaling. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureHardRecoilCutoffs (physicalRadialExtension physicalRadialExtension_eq)
open private radialExtension_smooth radialExtension_compact physicalRadialExtension_smooth
  norm_iteratedFDeriv_physicalRadialExtension_le argument_derivative_norm
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardRecoilCutoffs
open private markerWidth marker_zero from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
open private baseBump_contDiff markerRadial_smooth marker_zero_inner from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerSmooth
private theorem baseBump_compact : HasCompactSupport baseBump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  intro t ht
  have h : |t| < 1 := lt_of_not_ge fun h => ht (ite_eq_right (not_lt.mpr h))
  exact abs_le.mp h.le

private theorem marker_normalized_symbol_formula {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Body.marker a false (a ^ (-1 / 2 : ℝ) * t) =
      baseBump ((20 * a ^ (1 / 4 : ℝ)) * (t - 1)) := by
  unfold Body.marker
  simp only [Bool.false_eq_true, ite_false, sub_zero]
  congr 1
  rw [← mul_sub_one, ← mul_assoc, mul_assoc 20, ← Real.rpow_add ha]
  norm_num

private theorem marker_normalized_width_le {a : ℝ} (ha : 1 ≤ a) :
    markerWidth a ≤ a ^ (-1 / 2 : ℝ) / 20 := by
  rw [markerWidth, mul_inv_rev, ← Real.rpow_neg (zero_le_one.trans ha), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)) (by norm_num)

private def markerUnitRadial (a : ℝ) (q : Space3) : ℝ :=
  Body.marker a false (a ^ (-1 / 2 : ℝ) * ‖q‖)

private theorem markerUnitRadial_smooth {a : ℝ} (ha : 1 ≤ a) :
    ContDiff ℝ ∞ (markerUnitRadial a) := by
  let r := a ^ (-1 / 2 : ℝ)
  have he : markerUnitRadial a = (fun q : Space3 => Body.marker a false ‖q‖) ∘ (fun q => r • q) := by
    funext q
    have hr : 0 ≤ r := Real.rpow_nonneg (zero_le_one.trans ha) _
    simp [markerUnitRadial, norm_smul, Real.norm_of_nonneg hr, r]
  rw [he]
  exact (markerRadial_smooth ha).comp (contDiff_id.const_smul r)

private theorem markerUnitRadial_jet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (a : ℝ), 1 ≤ a →
    ∀ j ≤ m, ∀ q, ‖iteratedFDeriv ℝ j (markerUnitRadial a) q‖ ≤ C * (a ^ (1 / 4 : ℝ)) ^ j := by
  obtain ⟨L, hL, hBase⟩ := baseBump_compact.exists_bound_iteratedFDeriv baseBump_contDiff m
  obtain ⟨B, hB, hRad⟩ := radialExtension_compact.exists_bound_iteratedFDeriv radialExtension_smooth m
  let A := 20 * max 1 B
  have hA : 1 ≤ A := by dsimp [A]; linarith [le_max_left 1 B]
  refine ⟨(m.factorial : ℝ) * L * A ^ m, by positivity, ?_⟩
  intro a ha j hj q
  let r := a ^ (-1 / 2 : ℝ)
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hr : 0 < r := Real.rpow_pos_of_pos hp (-1 / 2 : ℝ)
  have hw : markerWidth a ≤ r / 20 := marker_normalized_width_le ha
  by_cases hq : ‖q‖ ∈ Icc (0.8 : ℝ) 1.3
  · let g (x : Space3) := (20 * a ^ (1 / 4 : ℝ)) * (-1 + physicalRadialExtension 8 x)
    have hg : ContDiff ℝ ∞ g := by
      exact contDiff_const.mul (contDiff_const.add (physicalRadialExtension_smooth 8))
    have heq : markerUnitRadial a =ᶠ[𝓝 q] baseBump ∘ g := by
      have hbox : ∀ᶠ x in 𝓝 q, 0.64 < ‖x‖ ∧ ‖x‖ < 1.36 := by
        exact (continuousAt_const.eventually_lt continuous_norm.continuousAt (by linarith [hq.1] : (0.64 : ℝ) < ‖q‖)).and
          (continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith [hq.2] : ‖q‖ < (1.36 : ℝ)))
      filter_upwards [hbox] with x hx
      have he := physicalRadialExtension_eq (R := 8) (by norm_num) x
        (by linarith [hx.1]) (by linarith [hx.2])
      rw [markerUnitRadial, marker_normalized_symbol_formula hp, Function.comp_apply]
      simp only [g, he]
      congr 2
      ring
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    have hD : 1 ≤ A * a ^ (1 / 4 : ℝ) := one_le_mul_of_one_le_of_one_le hA
      (Real.one_le_rpow ha (by norm_num))
    have hInner (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i g q‖ ≤ (A * a ^ (1 / 4 : ℝ)) ^ i := by
      change ‖iteratedFDeriv ℝ i (fun x => (20 * a ^ (1 / 4 : ℝ)) *
        (-1 + physicalRadialExtension 8 x)) q‖ ≤ _
      rw [argument_derivative_norm 8 (-1) _ hi, abs_of_nonneg (by positivity)]
      calc
        _ ≤ (20 * a ^ (1 / 4 : ℝ)) * B := mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_physicalRadialExtension_le (by norm_num : (1 : ℝ) ≤ 8) hi
            (hRad i (hij.trans hj)) q) (by positivity)
        _ ≤ A * a ^ (1 / 4 : ℝ) := by
          dsimp only [A]
          calc
            _ ≤ (20 * a ^ (1 / 4 : ℝ)) * max 1 B := by gcongr; exact le_max_right _ _
            _ = _ := by ring
        _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ hD hi
    calc
      _ ≤ (j.factorial : ℝ) * L * (A * a ^ (1 / 4 : ℝ)) ^ j :=
        norm_iteratedFDeriv_comp_le baseBump_contDiff hg (by exact_mod_cast le_top) q
          (fun i hi => hBase i (hi.trans hj) _) hInner
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr
  · have heq : markerUnitRadial a =ᶠ[𝓝 q] fun _ => 0 := by
      by_cases hLow : ‖q‖ < 0.8
      · filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hLow] with x hx
        apply marker_zero_inner hp
        have hSmall : r * ‖x‖ ≤ r * 0.8 := mul_le_mul_of_nonneg_left hx.le hr.le
        exact hSmall.trans (show r * 0.8 ≤ r - markerWidth a by linarith)
      · have hHi : 1.3 < ‖q‖ := lt_of_not_ge (fun he => hq ⟨le_of_not_gt hLow, he⟩)
        filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hHi] with x hx
        apply marker_zero hp
        have hBig : r * 1.3 ≤ r * ‖x‖ := mul_le_mul_of_nonneg_left hx.le hr.le
        exact (show r + markerWidth a ≤ r * 1.3 by linarith).trans hBig
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity

/-- The original annular leg after scaling all physical momenta by `1/a`
has all Cartesian derivatives of order `j` bounded by `C * a^(-j/4)`.
Constants are uniform in momenta and sufficiently large scale. -/
theorem oneDateMarkerAnnular_jet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (a : ℝ), 1 ≤ a →
    ∀ j ≤ m, ∀ q : Space3,
      ‖iteratedFDeriv ℝ j (fun x : Space3 => Body.marker a false ‖a⁻¹ • x‖) q‖ ≤
        C * (a ^ (-1 / 4 : ℝ)) ^ j := by
  obtain ⟨C, hC, hJet⟩ := markerUnitRadial_jet m
  refine ⟨C, hC, fun a ha j hj q => ?_⟩
  have hp : 0 < a := zero_lt_one.trans_le ha
  let r := a ^ (-1 / 2 : ℝ)
  let f := markerUnitRadial a
  have hr : 0 ≤ r := Real.rpow_nonneg hp.le _
  have heq : (fun x : Space3 => Body.marker a false ‖a⁻¹ • x‖) = fun x => f (r • x) := by
    funext x
    have hh : r * r = a⁻¹ := by
      dsimp [r]
      rw [← Real.rpow_add hp, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.rpow_neg_one]
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), f,
      markerUnitRadial, Real.norm_of_nonneg hr, ← mul_assoc, hh, r]
  rw [heq, congrFun (iteratedFDeriv_comp_const_smul r
    ((markerUnitRadial_smooth ha).of_le (by exact_mod_cast le_top))) q,
    norm_smul, norm_pow, Real.norm_of_nonneg hr]
  calc
    _ ≤ r ^ j * (C * (a ^ (1 / 4 : ℝ)) ^ j) :=
      mul_le_mul_of_nonneg_left (hJet a ha j hj (r • q)) (pow_nonneg hr _)
    _ = _ := by
      rw [mul_left_comm, ← mul_pow, ← Real.rpow_add hp]
      norm_num

end QG.Scalar.Laboratory
