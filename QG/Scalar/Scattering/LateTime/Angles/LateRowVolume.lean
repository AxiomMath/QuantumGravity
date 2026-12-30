import QG.Scalar.Scattering.Radial.OccupationPacketNorm
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart
import QG.Scalar.Scattering.LateTime.Angles.LateSpinJet
import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

/-! Cartesian integration of a majorant on the canonical unit-rest shape. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.LogMass

open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private lateSpin_total_unit lateSpin_mass_unit from QG.Scalar.Scattering.LateTime.Angles.LateSpinJet

private theorem lateRowVolume_packet (l : ℕ) {G : Shell (2 + l) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ q, G q ∂occupationPacketMeasure l) =
      ENNReal.ofReal ((2 * Real.pi) ^ 4)⁻¹ * ∫⁻ P : Four, occupationFibreIntegral l P G := by
  let Z := (2 * Real.pi) ^ 4
  have hZ : 0 < Z := by unfold Z; positivity
  have hW : Measurable (fun q : Shell (2 + l) => ENNReal.ofReal (onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  have hWZ : Measurable (fun q : Shell (2 + l) => ENNReal.ofReal (Z * onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  have hProd : Measurable (fun q => ENNReal.ofReal (Z * onShell q) * G q) := hWZ.mul hG
  change _ = ENNReal.ofReal Z⁻¹ * _
  rw [occupationPacketMeasure, lintegral_withDensity_eq_lintegral_mul _ hW hG,
    ← lintegral_occupation_full_shell l hG]
  change (∫⁻ q, ENNReal.ofReal (onShell q) * G q) =
    ENNReal.ofReal Z⁻¹ * ∫⁻ q, ENNReal.ofReal (Z * onShell q) * G q
  rw [← lintegral_const_mul'' _ hProd.aemeasurable]
  apply lintegral_congr
  intro q
  have hCZ : ENNReal.ofReal Z⁻¹ * ENNReal.ofReal Z = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul hZ.le, ← mul_assoc, ← mul_assoc, hCZ, one_mul]

private theorem lateRowVolume_fibre (l : ℕ) {H : Shell (2 + l) → ℝ≥0∞} {P : Four}
    (hP : P ∈ futureCone) (hH : Measurable H) (hR : Measurable (restShape (n := 2 + l))) :
    occupationFibreIntegral l P (H ∘ restShape) =
      ENNReal.ofReal (invariantMass P ^ (2 * l)) * ∫⁻ u, H u ∂occupationRestMeasure l := by
  rw [← lintegral_occupationFibreMeasure l P (hH.comp hR),
    occupationFibreMeasure_shellEquiv l P hP, lintegral_smul_measure, smul_eq_mul,
    lintegral_map (hH.comp hR) (fixedTotalShellEquiv l P hP).measurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_occupationRestMeasure_total l] with u hu
  simp only [Function.comp_apply, fixedTotalShellEquiv_apply, restShape_shellAt u hu P hP]

/-- A rest-shape majorant controls the Cartesian integral on the physical
unit-energy region and the unit spectator box. -/
theorem late_row_volume (c : Constants) (l n : ℕ) :
    ∃ J ≥ (0 : ℝ), ∀ H : Shell (2 + l) → ℝ≥0∞, Measurable H →
      ∀ F : Shell n × Shell (2 + l) → ℝ≥0∞,
        (∀ z, F z ≠ 0 → let q := c.hbar • z.2
          ‖z.1‖ ≤ 1 ∧ total q ∈ futureCone ∧ (total q).1 ≤ 1 ∧ F z ≤ H (restShape q)) →
        (∫⁻ z, F z ∂(volume : Measure (Shell n)).prod volume) ≤
          ENNReal.ofReal J * ∫⁻ u, H u ∂occupationRestMeasure l := by
  let S := closedBall (0 : Shell n) 1
  let R := closedBall (0 : Four) 1
  let s := (volume : Measure (Shell n)).real S
  let r := (volume : Measure Four).real R
  let W := ((2 * Real.pi) ^ 4)⁻¹
  have hS : MeasurableSet S := measurableSet_closedBall
  have hR : MeasurableSet R := measurableSet_closedBall
  have hs : ENNReal.ofReal s = volume S :=
    ENNReal.ofReal_toReal ((isCompact_closedBall (0 : Shell n) 1).measure_lt_top (μ := volume)).ne
  have hr : ENNReal.ofReal r = volume R :=
    ENNReal.ofReal_toReal ((isCompact_closedBall (0 : Four) 1).measure_lt_top (μ := volume)).ne
  have hs₀ : 0 ≤ s := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hJac : Continuous (fun q : Shell (2 + l) => jac c q ^ 2) := by
    unfold jac
    fun_prop
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Shell (2 + l)) 1).exists_bound_of_continuousOn
    hJac.continuousOn
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hBound (q : Shell (2 + l)) (hq : (total q).1 ≤ 1) : jac c q ^ 2 ≤ B := by
    have hq₁ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
      (shell_leg_norm_le_total q a).trans hq
    exact (le_abs_self _).trans ((hB₀ q (by simpa [mem_closedBall] using hq₁)).trans (le_max_right _ _))
  refine ⟨s * ((B * W) * r), by positivity, ?_⟩
  intro H hH F hF
  let D : Set (Shell (2 + l)) := {q | total q ∈ futureCone ∧ (total q).1 ≤ 1}
  have hTot : Measurable (total (n := 2 + l)) := by unfold total nullVec; fun_prop
  have hD : MeasurableSet D :=
    (hTot isOpen_futureCone.measurableSet).inter (measurableSet_le hTot.fst measurable_const)
  have hRest : Measurable (restShape (n := 2 + l)) := by
    unfold restShape rest boostTo invariantMass total minkowski nullVec
    fun_prop
  let G := D.indicator (H ∘ restShape)
  have hG : Measurable G := (hH.comp hRest).indicator hD
  let g := fun z : Shell (2 + l) => G (c.hbar • z)
  have hg : Measurable g := hG.comp (measurable_const_smul _)
  let A : Shell n × Shell (2 + l) → ℝ≥0∞ :=
    (Prod.fst ⁻¹' S).indicator (g ∘ Prod.snd)
  have hA : Measurable A := (hg.comp measurable_snd).indicator (measurable_fst hS)
  have hFA (z : Shell n × Shell (2 + l)) : F z ≤ A z := by
    by_cases h : F z = 0
    · rw [h]
      exact zero_le
    obtain ⟨hs₀, hp, he, hF'⟩ := hF z h
    have hs₁ : z.1 ∈ S := by simpa [S, mem_closedBall, dist_eq_norm] using hs₀
    have hD₁ : c.hbar • z.2 ∈ D := ⟨hp, he⟩
    change F z ≤ (Prod.fst ⁻¹' S).indicator (g ∘ Prod.snd) z
    rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from hs₁)]
    change F z ≤ D.indicator (H ∘ restShape) (c.hbar • z.2)
    rw [indicator_of_mem hD₁]
    exact hF'
  let I := ∫⁻ u, H u ∂occupationRestMeasure l
  have hFibre :
      (∫⁻ P : Four, occupationFibreIntegral l P G) ≤ volume R * I := by
    calc
      _ ≤ ∫⁻ P, R.indicator (fun _ => I) P := by
        apply lintegral_mono
        intro P
        change occupationFibreIntegral l P G ≤ R.indicator (fun _ => I) P
        by_cases hP : P ∈ futureCone
        · by_cases hE : P.1 ≤ 1
          · have hPR : P ∈ R := by
              simpa [R, mem_closedBall, dist_eq_norm] using lateSpin_total_unit hP hE
            rw [indicator_of_mem hPR]
            have he : occupationFibreIntegral l P G =
                occupationFibreIntegral l P (H ∘ restShape) :=
              occupationFibreIntegral_congr_total l P fun q hq =>
                indicator_of_mem (show q ∈ D from ⟨hq ▸ hP, hq ▸ hE⟩) _
            rw [he, lateRowVolume_fibre l hP hH hRest]
            have hm : ENNReal.ofReal (invariantMass P ^ (2 * l)) ≤ 1 := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (pow_le_one₀
                (invariantMass_pos_of_future P hP).le (lateSpin_mass_unit hP hE))
            calc
              _ ≤ 1 * I := by gcongr
              _ = I := one_mul _
          · rw [occupationFibreIntegral_eq_zero_of_eq_zero_on_total l P
              (fun q hq => indicator_of_notMem (show q ∉ D from fun hqD =>
                hE (hq ▸ hqD.2)) _)]
            exact zero_le
        · rw [occupationFibreIntegral_eq_zero_outside l hP G]
          exact zero_le
      _ = _ := by rw [lintegral_indicator hR, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hActive : (∫⁻ z, g z) ≤ ENNReal.ofReal ((B * W) * r) * I := by
    rw [← lintegral_occupationPacketMeasure_cartesian c l hg]
    calc
      _ = ∫⁻ q, ENNReal.ofReal (jac c q ^ 2) * G q ∂occupationPacketMeasure l := by
        apply lintegral_congr
        intro q
        change _ * G (c.hbar • (c.hbar⁻¹ • q)) = _
        rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
      _ ≤ ∫⁻ q, ENNReal.ofReal B * G q ∂occupationPacketMeasure l := by
        apply lintegral_mono
        intro q
        change ENNReal.ofReal (jac c q ^ 2) * G q ≤ ENNReal.ofReal B * G q
        by_cases hq : q ∈ D
        · gcongr
          exact hBound q hq.2
        · simp only [G, indicator_of_notMem hq, mul_zero, le_refl]
      _ = ENNReal.ofReal (B * W) * ∫⁻ P : Four, occupationFibreIntegral l P G := by
        rw [lintegral_const_mul'' _ hG.aemeasurable, lateRowVolume_packet l hG, ← mul_assoc]
        exact congrArg (fun x => x * ∫⁻ P : Four, occupationFibreIntegral l P G)
          (ENNReal.ofReal_mul hB).symm
      _ ≤ ENNReal.ofReal (B * W) * (volume R * I) := by gcongr
      _ = _ := by rw [← hr, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hB hW)]
  calc
    _ ≤ ∫⁻ z, A z ∂(volume : Measure (Shell n)).prod volume := lintegral_mono hFA
    _ = volume S * ∫⁻ z, g z := by
      rw [lintegral_prod _ hA.aemeasurable]
      calc
        _ = ∫⁻ x, S.indicator (fun _ => ∫⁻ z, g z) x := by
          apply lintegral_congr
          intro x
          by_cases hx : x ∈ S
          · simp [A, hx]
          · simp [A, hx]
        _ = _ := by rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ ≤ volume S * (ENNReal.ofReal ((B * W) * r) * I) := by gcongr
    _ = _ := by rw [← hs, ← mul_assoc, ← ENNReal.ofReal_mul hs₀]

end QG.Scalar.Scattering
