import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! Comparison of flat and physical radial energies on the equatorial cut. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The flat energy is bounded by the physical energy with the same
control constant at every harmonic and time jet. -/
theorem stationVary_flat {b a B : ℝ} {d : ℕ} (hB : 1 ≤ B)
    (ha : a ≤ 0) (hb : 0 < b) {u v : ℝ × ℝ → ℝ}
    (h : StationWaveControl b a B d u v)
    (m : ModeIndex) (Y : ℝ × ℝ → ℝ) (j : ℕ)
    (hY : ∀ x ∈ Ioc 0 b, ContDiffAt ℝ 1 (stationWaveTime Y j) (0,x))
    (hi : IntegrableOn (fun x => stationWaveDensity (stationWaveMass id u m)
      (stationWaveTime Y j) (0,x)) (Ioc 0 b)) :
    IntegrableOn (fun x => stationWaveDensity (stationWaveMass id 0 m)
      (stationWaveTime Y j) (0,x)) (Ioc 0 b) ∧
    0 ≤ stationWaveCut b 0 0 m Y j ∧ stationWaveCut b 0 0 m Y j ≤ B * stationWaveCut b 0 u m Y j := by
  let Z := stationWaveTime Y j
  let W₀ := stationWaveMass id 0 m
  let W := stationWaveMass id u m
  let E₀ (x : ℝ) := stationWaveDensity W₀ Z (0,x)
  let E (x : ℝ) := stationWaveDensity W Z (0,x)
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  have hAng : 0 ≤ angular m := by unfold angular; positivity
  have hFlat (x : ℝ) : W₀ (0,x) = 1 + angular m / x^2 := by simp [W₀, stationWaveMass]
  have hMass (x : ℝ) (hx : x ∈ Ioc 0 b) : W₀ (0,x) ≤ B * W (0,x) := by
    have hLower := (h.bounds (0,x) ha (by simpa only [zero_add] using hx.2) hx.1.le).2.1
    have hFactor : 1 ≤ B * (1+x^2*u (0,x)) := by
      simpa only [one_div, mul_comm B] using (div_le_iff₀ hBPos).mp (by simpa only [one_div] using hLower)
    calc
      _ = 1 + angular m / x^2 := hFlat x
      _ ≤ B + (angular m / x^2) * (B * (1+x^2*u (0,x))) :=
        add_le_add hB (le_mul_of_one_le_right (div_nonneg hAng (sq_nonneg _)) hFactor)
      _ = _ := by simp only [W, stationWaveMass, id_eq]; ring
  have hPoint (x : ℝ) (hx : x ∈ Ioc 0 b) : 0 ≤ E₀ x ∧ E₀ x ≤ B * E x := by
    have hW₀ : 0 ≤ W₀ (0,x) := by rw [hFlat]; positivity
    constructor
    · unfold E₀ stationWaveDensity
      positivity
    · have hDerivs :
          (angularSliceDeriv Z (0,x))^2 + (radialSliceDeriv Z (0,x))^2 ≤
            B * ((angularSliceDeriv Z (0,x))^2 + (radialSliceDeriv Z (0,x))^2) :=
        le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hB
      have hValue := mul_le_mul_of_nonneg_right (hMass x hx) (sq_nonneg (Z (0,x)))
      simpa only [E₀, E, stationWaveDensity, mul_add, mul_assoc] using add_le_add hDerivs hValue
  have hECont : ContinuousOn E₀ (Ioc 0 b) := by
    have hSlice : Continuous (fun x : ℝ => ((0:ℝ),x)) :=
      continuous_const.prodMk continuous_id
    have hZ : ContinuousOn (fun x : ℝ => Z (0,x)) (Ioc 0 b) := fun x hx =>
      ((hY x hx).continuousAt.comp hSlice.continuousAt).continuousWithinAt
    have hD : ContinuousOn (fun x : ℝ => fderiv ℝ Z (0,x)) (Ioc 0 b) := fun x hx =>
      (((hY x hx).continuousAt_fderiv one_ne_zero).comp hSlice.continuousAt).continuousWithinAt
    have hTime : ContinuousOn (fun x : ℝ => angularSliceDeriv Z (0,x)) (Ioc 0 b) :=
      (hD.clm_apply (g := fun _ => (1,0)) continuousOn_const).congr
        fun x hx => angularSliceDeriv_eq (hY x hx).differentiableAt_one
    have hRadial : ContinuousOn (fun x : ℝ => radialSliceDeriv Z (0,x)) (Ioc 0 b) :=
      (hD.clm_apply (g := fun _ => (0,1)) continuousOn_const).congr
        fun x hx => radialSliceDeriv_eq (hY x hx).differentiableAt_one
    have hWeight : ContinuousOn (fun x : ℝ => W₀ (0,x)) (Ioc 0 b) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      simp_rw [hFlat]
      exact continuousAt_const.add
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx.1.ne'))
    exact ((hTime.pow 2).add (hRadial.pow 2)).add (hWeight.mul (hZ.pow 2))
  have hAE := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc 0 b))
  have hDom : IntegrableOn (fun x => B * E x) (Ioc 0 b) := hi.const_mul B
  have hInt : IntegrableOn E₀ (Ioc 0 b) :=
    hDom.mono_nonneg (hECont.aestronglyMeasurable measurableSet_Ioc)
      (hAE.mono fun x hx => (hPoint x hx).1) (hAE.mono fun x hx => (hPoint x hx).2)
  refine ⟨hInt, ?_, ?_⟩
  · rw [stationWaveCut, sub_zero, intervalIntegral.integral_of_le hb.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx => (hPoint x hx).1)
  · simp only [stationWaveCut, sub_zero, intervalIntegral.integral_of_le hb.le]
    change (∫ x in Ioc 0 b, E₀ x) ≤ B * ∫ x in Ioc 0 b, E x
    rw [← integral_const_mul]
    exact setIntegral_mono_on hInt hDom measurableSet_Ioc (fun x hx => (hPoint x hx).2)

end QG.Scalar.Measurements.Stations
