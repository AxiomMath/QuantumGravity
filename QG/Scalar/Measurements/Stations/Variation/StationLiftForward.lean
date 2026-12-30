import QG.Scalar.Measurements.Stations.Waves.StationWaveBall
import QG.Scalar.Measurements.Stations.Variation.StationLiftFlux

/-! Forward control of the characteristic trace by the flat initial energy. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveBall_mem stationWaveBall_face from QG.Scalar.Measurements.Stations.Waves.StationWaveBall
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

theorem stationLift_forward {B : ℝ} (hB : 1 ≤ B) :
    ∃ L > (0:ℝ), ∀ {b : ℝ}, 0 < b → ∀ {u v : ℝ × ℝ → ℝ},
      StationWaveControl b 0 B 0 u v → ∀ (m : ModeIndex) (Y : ℝ × ℝ → ℝ),
      StationWaveField b 0 0 (stationWavePotential id u v m) Y
        (fun _ x => Y (b-x,x)) →
      IntegrableOn (fun x => stationWaveDensity (stationWaveMass id 0 m) Y (0,x)) (Ioc 0 b) →
      let k := fun x => Y (b-x,x)
      (∫ x in (0:ℝ)..b, (deriv k x)^2 + (1+(m.degree:ℝ))^2 * (k x)^2) ≤
        L * stationWaveCut b 0 0 m Y 0 := by
  obtain ⟨A, hA, hCoeff⟩ := stationWavePotential_bounds hB 0
  obtain ⟨C, hC, hPoint⟩ := stationWavePoint hA 0
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  refine ⟨A * Real.exp (C*B) * B, by positivity, ?_⟩
  intro b hb u v hBox m Y hY hInput k
  let S := seedMasterGraphTriangle 1 b
  let D := 1+(m.degree:ℝ)
  let W := stationWaveMass id u m
  let V := stationWavePotential id u v m
  let E := stationWaveDensity W Y
  let F := stationWaveFlux Y
  have hD : 1 ≤ D := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hbB : b ≤ B := (hBox.bounds (0,b) le_rfl (by simp) hb.le).1
  have hW (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    obtain ⟨hu, hv⟩ := hBox.regular p ht htx hx.le
    obtain ⟨hRadius, hLow, hHigh, hJet⟩ := hBox.bounds p ht htx hx.le
    exact hCoeff m id u v p contDiffAt_id hu hv hx hRadius hLow hHigh hJet
  have hYOn (p : ℝ × ℝ) (hp : p ∈ S) : ContDiffAt ℝ 1 Y p := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    rcases hp.1.1.eq_or_lt with he | hx
    · rw [show p = (p.1,0) from Prod.ext rfl he.symm]
      simpa only [stationWaveTime_zero] using
        (hY.axis p.1 ⟨ht, by linarith only [htx, he]⟩ 0 le_rfl).1
    · exact (hY.regular p ht htx hx).of_le (by norm_num)
  have hCurrent (p : ℝ × ℝ) (hp : p ∈ S) (hx : 0 < p.2) :
      ContDiffAt ℝ 1 E p ∧ ContDiffAt ℝ 1 F p ∧
        |angularSliceDeriv E p + radialSliceDeriv F p| ≤ C * E p := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    obtain ⟨hw, hv, hw₀, hScale, hd, hGap, hJet, _⟩ := hW p hp hx
    simpa only [stationWaveTime_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      using hPoint hD W V Y p hw hv (hY.regular p ht htx hx) hw₀ hScale hd hGap hJet
        0 le_rfl (hY.equation p ht htx hx 0 le_rfl)
  let K (p : ℝ × ℝ) := p.2^2 + angular m * (1+p.2^2*u p)
  have hu : ContinuousOn u S := fun p hp =>
    (hBox.regular p (stationWaveBall_mem hp).1 (stationWaveBall_mem hp).2
      hp.1.1).1.continuousAt.continuousWithinAt
  have hK : ContinuousOn K S := (continuous_snd.continuousOn.pow 2).add
    (continuousOn_const.mul (continuousOn_const.add ((continuous_snd.continuousOn.pow 2).mul hu)))
  have hFactor (p : ℝ × ℝ) (_ : p ∈ S) (hx : 0 < p.2) : K p = p.2^2 * W p := by
    dsimp only [K, W, stationWaveMass, id]
    field_simp
  obtain ⟨E₀, F₀, hE₀, hF₀, hAxis, hMatch⟩ := stationWaveAxis hb W Y K hK hFactor hYOn
    (fun t ht => by simpa only [stationWaveTime_zero] using (hY.axis t ht 0 le_rfl).2)
  have hTraceEq (x : ℝ) (hx : x ∈ Ioc 0 b) :
      E (b-x,x) + F (b-x,x) = (deriv k x)^2 + W (b-x,x) * (k x)^2 :=
    stationWaveCurrent_trace W b x ((hYOn _ (stationWaveBall_face hx)).differentiableAt_one)
  have hGraph (x : ℝ) (hx : x ∈ Ioc 0 b) : 0 ≤ E (b-x,x) + F (b-x,x) := by
    rw [hTraceEq x hx]
    have hMass : 0 ≤ W (b-x,x) := zero_le_one.trans (hW _ (stationWaveBall_face hx) hx.1).2.2.1
    positivity
  obtain ⟨hEInt, hGraphInt, hFlux⟩ := stationLift_flux hb hC.le E F E₀ F₀ hE₀ hF₀
    hAxis hMatch (fun p hp hx => ⟨(hCurrent p hp hx).1, (hCurrent p hp hx).2.1⟩)
    hGraph (fun p hp hx => (le_abs_self _).trans (hCurrent p hp hx).2.2)
  have hTraceReg (x : ℝ) (hx : x ∈ Icc 0 b) : ContDiffAt ℝ 1 k x := by
    have hp : (b-x,x) ∈ S := ⟨hx, sub_nonneg.mpr hx.2, (one_mul _).symm.le⟩
    exact (hYOn _ hp).comp (f := fun r : ℝ => (b-r,r)) x
      ((contDiffAt_const.sub contDiffAt_id).prodMk contDiffAt_id)
  have hTraceInt : IntervalIntegrable (fun x => (deriv k x)^2 + D^2 * (k x)^2) volume 0 b := by
    have hk : ContinuousOn k (Icc 0 b) := fun x hx =>
      (hTraceReg x hx).continuousAt.continuousWithinAt
    have hk' : ContinuousOn (deriv k) (Icc 0 b) := fun x hx =>
      ((hTraceReg x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact ((hk'.pow 2).add (continuousOn_const.mul (hk.pow 2))).intervalIntegrable_of_Icc hb.le
  have hTrace : (∫ x in (0:ℝ)..b, (deriv k x)^2 + D^2 * (k x)^2) ≤
      A * (∫ x in (0:ℝ)..b, E (b-x,x) + F (b-x,x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hb.le hTraceInt (hGraphInt.const_mul A)
    intro x hx
    have hx' : x ∈ Ioc 0 b := ⟨hx.1, hx.2.le⟩
    rw [hTraceEq x hx', mul_add, ← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hA)
      (mul_le_mul_of_nonneg_right ((hW _ (stationWaveBall_face hx') hx.1).2.2.2.1) (sq_nonneg _))
  let WFlat := stationWaveMass id 0 m
  let flatDensity (x : ℝ) := stationWaveDensity WFlat Y (0,x)
  have hAngular : 0 ≤ angular m := by unfold angular; positivity
  have hMass (p : ℝ × ℝ) (hp : p ∈ S) : W p ≤ B * WFlat p := by
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hp
    have hUpper := (hBox.bounds p ht htx hp.1.1).2.2.1
    have hPrincipal : angular m * (1+p.2^2*u p) / p.2^2 ≤ B * (angular m / p.2^2) := by
      rw [← mul_div_assoc, mul_comm B (angular m)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper hAngular) (sq_nonneg _)
    simp only [W, WFlat, stationWaveMass, id, Pi.zero_apply, mul_zero, add_zero, mul_one]
    rw [mul_add B, mul_one]
    exact add_le_add hB hPrincipal
  have hFlatInt : IntervalIntegrable flatDensity volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hInput
  have hFlatNonneg : 0 ≤ ∫ x in (0:ℝ)..b, flatDensity x := by
    apply intervalIntegral.integral_nonneg hb.le
    intro x _
    have hWFlat : 0 ≤ WFlat (0,x) := by
      simp only [WFlat, stationWaveMass, id, Pi.zero_apply, mul_zero, add_zero, mul_one]
      positivity
    dsimp only [flatDensity, stationWaveDensity]
    positivity
  have hCut : (∫ x in (0:ℝ)..b, E (0,x)) ≤ B * ∫ x in (0:ℝ)..b, flatDensity x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hb.le hEInt (hFlatInt.const_mul B)
    intro x hx
    have hp : (0,x) ∈ S :=
      ⟨⟨hx.1.le, hx.2.le⟩, le_rfl, mul_nonneg zero_le_one (sub_nonneg.mpr hx.2.le)⟩
    dsimp only [E, flatDensity, stationWaveDensity]
    calc
      _ ≤ B * (angularSliceDeriv Y (0,x))^2 + B * (radialSliceDeriv Y (0,x))^2 +
          (B * WFlat (0,x)) * (Y (0,x))^2 :=
        add_le_add (add_le_add (le_mul_of_one_le_left (sq_nonneg _) hB)
          (le_mul_of_one_le_left (sq_nonneg _) hB))
          (mul_le_mul_of_nonneg_right (hMass _ hp) (sq_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ A * (∫ x in (0:ℝ)..b, E (b-x,x) + F (b-x,x)) := hTrace
    _ ≤ A * (Real.exp (C*b) * ∫ x in (0:ℝ)..b, E (0,x)) :=
      mul_le_mul_of_nonneg_left hFlux hA₀.le
    _ ≤ A * (Real.exp (C*b) * (B * ∫ x in (0:ℝ)..b, flatDensity x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCut (Real.exp_pos _).le) hA₀.le
    _ ≤ A * (Real.exp (C*B) * (B * ∫ x in (0:ℝ)..b, flatDensity x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbB hC.le))
        (mul_nonneg hB₀.le hFlatNonneg)) hA₀.le
    _ = _ := by
      simp only [stationWaveCut, stationWaveTime_zero, sub_zero, flatDensity, WFlat]
      ring

end QG.Scalar.Measurements.Stations
