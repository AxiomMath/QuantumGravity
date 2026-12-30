import QG.Scalar.Measurements.Stations.Variation.StationVaryForm

/-! On odd modes the flat equatorial energy controls the two derivative slots
and the degree-weighted configuration slot. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_succ from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem StationVaryForm.slots {b L : ℝ} (hb : 0 < b)
    {J : ModeIndex → ℝ × ℝ → ℝ} {j q : ℕ} (h : StationVaryForm b J j q L)
    (hd : ∀ m, ∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 (stationWaveTime (J m) j) (0,x))
    (S : Finset ModeIndex) (hS : ∀ m ∈ S, m.type = .odd) :
    let f := fun m x => stationWaveTime (J m) j (0,x)
    let g := fun m x => stationWaveTime (J m) (j+1) (0,x)
    let A := fun m x => ((g m x)^2 + (deriv (f m) x)^2 +
      ((1+(m.degree:ℝ))*f m x / x)^2) / (1+(m.degree:ℝ))^q
    (∀ m ∈ S, IntegrableOn (A m) (Ioc 0 b)) ∧
      (∑ m ∈ S, ∫ x in Ioc 0 b, A m x) ≤ 2*L := by
  intro f g A
  let D (m : ModeIndex) := 1 + (m.degree : ℝ)
  let E (m : ModeIndex) (x : ℝ) :=
    stationWaveDensity (stationWaveMass id 0 m) (stationWaveTime (J m) j) (0,x)
  let cut (m : ModeIndex) := stationWaveCut b 0 0 m (J m) j / D m ^ q
  have hD (m : ModeIndex) : 0 < D m := by dsimp [D]; positivity
  have hDensity (m : ModeIndex) (x : ℝ) :
      E m x = (g m x)^2 + (deriv (f m) x)^2 + (1 + angular m / x^2) * (f m x)^2 := by
    dsimp only [E]
    rw [stationWaveDensity, ← stationWaveTime_succ]
    simp [stationWaveMass, radialSliceDeriv, f, g]
  have hPoint (m : ModeIndex) (hm : m ∈ S) (x : ℝ) :
      0 ≤ A m x ∧ A m x ≤ 2 * (E m x / D m ^ q) := by
    have hDegree : 2 ≤ (m.degree : ℝ) := by
      exact_mod_cast m.high (by rw [hS m hm]; decide)
    have hAngular : D m ^ 2 ≤ 2 * angular m := by
      dsimp only [D, angular]
      nlinarith only [mul_nonneg (show 0 ≤ (m.degree : ℝ) - 1 by linarith)
        (show 0 ≤ 1 + (m.degree : ℝ) by positivity)]
    have hConfig : (D m * f m x / x)^2 ≤
        2 * ((1 + angular m / x^2) * (f m x)^2) := by
      calc
        _ = D m ^ 2 * ((f m x)^2 / x^2) := by rw [div_pow, mul_pow, mul_div_assoc]
        _ ≤ (2 * angular m) * ((f m x)^2 / x^2) :=
          mul_le_mul_of_nonneg_right hAngular (div_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (2 * (angular m / x^2)) * (f m x)^2 := by ring
        _ ≤ (2 * (1 + angular m / x^2)) * (f m x)^2 :=
          mul_le_mul_of_nonneg_right (by linarith only) (sq_nonneg _)
        _ = _ := by ring
    constructor
    · change 0 ≤ ((g m x)^2 + (deriv (f m) x)^2 + (D m * f m x / x)^2) / D m ^ q
      positivity
    · change ((g m x)^2 + (deriv (f m) x)^2 + (D m * f m x / x)^2) / D m ^ q ≤ _
      rw [hDensity, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by linarith only [hConfig, sq_nonneg (g m x), sq_nonneg (deriv (f m) x)])
        (pow_nonneg (hD m).le q)
  have hContinuous (m : ModeIndex) : ContinuousOn (A m) (Ioc 0 b) := by
    let Z := stationWaveTime (J m) j
    have hSlice : Continuous (fun x : ℝ => ((0:ℝ),x)) :=
      continuous_const.prodMk continuous_id
    have hReg (x : ℝ) (hx : x ∈ Ioc 0 b) : ContDiffAt ℝ 1 Z (0,x) :=
      hd m x (Ioc_subset_Icc_self hx)
    have hF : ContinuousOn (f m) (Ioc 0 b) := fun x hx =>
      ((hReg x hx).continuousAt.comp hSlice.continuousAt).continuousWithinAt
    have hDerivative : ContinuousOn (fun x : ℝ => fderiv ℝ Z (0,x)) (Ioc 0 b) := fun x hx =>
      (((hReg x hx).continuousAt_fderiv one_ne_zero).comp hSlice.continuousAt).continuousWithinAt
    have hTime : ContinuousOn (g m) (Ioc 0 b) := by
      refine (hDerivative.clm_apply (g := fun _ => (1,0)) continuousOn_const).congr ?_
      intro x hx
      change stationWaveTime (J m) (j+1) (0,x) = _
      rw [stationWaveTime_succ]
      exact angularSliceDeriv_eq (hReg x hx).differentiableAt_one
    have hRadial : ContinuousOn (deriv (f m)) (Ioc 0 b) :=
      (hDerivative.clm_apply (g := fun _ => (0,1)) continuousOn_const).congr
        fun x hx => radialSliceDeriv_eq (hReg x hx).differentiableAt_one
    have hConfig : ContinuousOn (fun x => D m * f m x / x) (Ioc 0 b) :=
      (continuousOn_const.mul hF).div continuousOn_id (fun _ hx => hx.1.ne')
    exact (((hTime.pow 2).add (hRadial.pow 2)).add (hConfig.pow 2)).div_const _
  have hDom (m : ModeIndex) : IntegrableOn (fun x => 2 * (E m x / D m ^ q)) (Ioc 0 b) :=
    ((h.1 m).1.div_const _).const_mul _
  have hAE := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc 0 b))
  have hInt (m : ModeIndex) (hm : m ∈ S) : IntegrableOn (A m) (Ioc 0 b) :=
    (hDom m).mono_nonneg ((hContinuous m).aestronglyMeasurable measurableSet_Ioc)
      (hAE.mono fun x _ => (hPoint m hm x).1) (hAE.mono fun x _ => (hPoint m hm x).2)
  have hBound (m : ModeIndex) (hm : m ∈ S) : (∫ x in Ioc 0 b, A m x) ≤ 2 * cut m := by
    have hCut : (∫ x in Ioc 0 b, E m x) = stationWaveCut b 0 0 m (J m) j := by
      rw [stationWaveCut, sub_zero, intervalIntegral.integral_of_le hb.le]
    calc
      _ ≤ ∫ x in Ioc 0 b, 2 * (E m x / D m ^ q) :=
        setIntegral_mono_on (hInt m hm) (hDom m) measurableSet_Ioc (fun x _ => (hPoint m hm x).2)
      _ = _ := by rw [integral_const_mul, integral_div, hCut]
  have hCutSum : Summable cut ∧ (∑' m, cut m) ≤ L := h.2
  have hFinite : (∑ m ∈ S, cut m) ≤ L :=
    (hCutSum.1.sum_le_tsum S
      (fun m _ => div_nonneg (h.1 m).2 (pow_nonneg (hD m).le q))).trans hCutSum.2
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∑ m ∈ S, 2 * cut m := Finset.sum_le_sum hBound
    _ = 2 * ∑ m ∈ S, cut m := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * L := mul_le_mul_of_nonneg_left hFinite (by norm_num)

end QG.Scalar.Measurements.Stations
