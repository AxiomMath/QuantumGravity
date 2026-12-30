import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedSourceDefect

/-! Weighted Fourier control of the physical mean readouts used by Kirchhoff. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private axisDerivative axisDerivative_measurable axisDerivative_L1_le
  iteratedDeriv_mean_line from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMeanDerivatives
open private contDiff_one_carrierMeanReadout from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanSourceBudget
open private cutDensity_measurable from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

/-- The order-twelve Fourier L¹ norm of the zero mode controls every
pure mean readout through order eleven and all its first spatial derivatives. -/
theorem carrierCut_axis_mean_source_le_of_zeroMode (n : ℕ) (f : CylinderL2)
    {L : ℝ≥0∞} (hL : L < ∞)
    (hf : modeSourceNorm 12 1 (carrierMeanMode (fun l k => cylinderCut n f (l,k))) ≤ L)
    (x : Space3) (i : Axis) (d : ℕ) (hd : d ≤ 11) :
    let N := ‖(auxFourierNormalization : ℂ)‖
    let F := fun _ : ℝ => carrierCutAxisJet n i d f
    |carrierRealMean n F 0 x| ≤ N*L.toReal ∧
      ‖carrierCutRealMeanGradient n F (0,x)‖ ≤ 3*(N*L.toReal) := by
  intro N F
  let a : ModeDensity := carrierMeanMode (fun l k => cylinderCut n f (l,k))
  let b := axisDerivative i d a
  have ha : ∀ l, Measurable (a l) := carrierMeanMode_measurable (cutDensity_measurable n f)
  have hb : ∀ l, Measurable (b l) := axisDerivative_measurable i d ha
  have h₁ : modeSourceNorm 1 1 b ≤ L := (axisDerivative_L1_le i d 1 ha).trans
    ((modeSourceNorm_order_mono (show 1+d ≤ 12 by omega) 1 a).trans hf)
  have h₀ := (modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 b).trans h₁
  have hRead y : carrierCutMeanReadout n y f = carrierMeanReadout a y := by
    rw [carrierCutMeanReadout_apply]
    apply carrierMeanReadout_congr
    exact .of_forall fun k => by simp only [a,carrierMeanMode,ite_true]
  have hEq y : carrierCutMeanReadout n y (carrierCutAxisJet n i d f) = carrierMeanReadout b y := by
    have hEq₀ := congrFun (iteratedDeriv_carrierCutMean_line n i d f y) 0
    have hA₁ : modeSourceNorm d 1 a < ∞ :=
      ((modeSourceNorm_order_mono (hd.trans (by decide : 11 ≤ 12)) 1 a).trans hf).trans_lt hL
    simp only [zero_smul,add_zero] at hEq₀
    rw [hEq₀.symm]
    simp_rw [hRead]
    rw [iteratedDeriv_mean_line ha i d hA₁]
    simp only [zero_smul,add_zero,b]
  have hPrice {z : ModeDensity} (hm : ∀ l, Measurable (z l)) (hz : modeSourceNorm 0 1 z ≤ L) :
      ‖carrierMeanReadout z x‖ ≤ N*L.toReal := by
    have h := (carrierMeanReadout_enorm_le x (hm 0).aestronglyMeasurable).trans (mul_le_mul_right hz _)
    simpa only [toReal_enorm,ENNReal.toReal_mul,N] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top hL.ne) h
  have hValue : |carrierRealMean n F 0 x| ≤ N*L.toReal := by
    change |(carrierCutMeanReadout n x (carrierCutAxisJet n i d f)).re| ≤ _
    rw [hEq]
    exact (Complex.abs_re_le_norm _).trans (hPrice hb h₀)
  refine ⟨hValue,?_⟩
  let R := carrierCutRealMeanGradient n F (0,x)
  have hDer := hasFDerivAt_carrierRealMean_space n F 0 x
  have hFunc : carrierRealMean n F 0 = fun y => (carrierMeanReadout b y).re := by
    funext y
    change (carrierCutMeanReadout n y (carrierCutAxisJet n i d f)).re = _
    rw [hEq]
  rw [hFunc] at hDer
  have hDifferentiable := (contDiff_one_carrierMeanReadout hb (h₁.trans_lt hL)).differentiable one_ne_zero x
  have hR : R = Complex.reCLM.comp (fderiv ℝ (carrierMeanReadout b) x) :=
    hDer.unique (Complex.reCLM.hasFDerivAt.comp x hDifferentiable.hasFDerivAt)
  have hAx (j : Axis) : ‖R (axis j)‖ ≤ N*L.toReal := by
    rw [hR,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
      fderiv_carrierMeanReadout_apply_axis b x j hb (h₁.trans_lt hL),Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans (hPrice (phaseModeDerivative_measurable 0 j hb) ?_)
    have h := modeSourceNorm_phaseModeDerivative_le 0 j 0 hb
    simp at h
    exact h.trans h₁
  refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [N]; positivity) fun y => ?_
  calc
    ‖R y‖ = ‖∑ j : Axis, R (y j • axis j)‖ := by rw [← map_sum,QG.Geometry.axis_sum]
    _ ≤ ∑ j : Axis, ‖R (y j • axis j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, ‖y‖ * (N*L.toReal) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul,norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le y j) (hAx j) (norm_nonneg _) (norm_nonneg _)
    _ = 3*(N*L.toReal)*‖y‖ := by simp [Axis,nsmul_eq_mul]; ring

/-- The actual mass-inverted commuted mean source accepts an order-twelve
zero-harmonic Fourier bound on its unprojected flat source and a fixed
order-thirty Fourier cap for the two defect inputs. -/
theorem eventually_carrierCompressed_axis_mean_source_le {e : ℝ} (he : 0 < e)
    {G L : ℝ≥0∞} (hG : G < ∞) (hL : L < ∞) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : CylinderL1) (f g : CylinderL2),
      ‖a‖ ≤ 1 / 2 →
      eLpNorm (cylinderWeightedMode 15 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      eLpNorm (cylinderWeightedMode 15 (fun l k => (f-g) (l,k))) 2 phaseFrequencyMeasure ≤ G →
      modeSourceNorm 12 1 (carrierMeanMode (fun l k => (f-g) (l,k))) ≤ L →
      ∀ x i (d : ℕ), d ≤ 11 →
      let F := Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) - g
      let H := fun _ : ℝ => carrierCutAxisJet n i d F
      let N := ‖(auxFourierNormalization : ℂ)‖
      |carrierRealMean n H 0 x| ≤ N*(L.toReal+e) ∧
        ‖carrierCutRealMeanGradient n H (0,x)‖ ≤ 3*(N*(L.toReal+e)) := by
  filter_upwards [eventually_carrierCompressed_modeSource_defect_le he hG] with n hn
  intro a f g ha hf hfg hMean x i d hd F H N
  let W : ModeDensity := fun l k => cylinderCut n F (l,k)
  let U : ModeDensity := fun l k => (f-g) (l,k)
  have hMeas l : Measurable ((W-U) l) :=
    (cutDensity_measurable n F l).sub ((Lp.stronglyMeasurable (f-g)).measurable.comp
      (measurable_const.prodMk measurable_id))
  have hErr : modeSourceNorm 12 1 (carrierMeanMode (W-U)) ≤ ENNReal.ofReal e :=
    (modeSourceNorm_mean_le 12 1 hMeas).trans (hn a f g ha hf hfg)
  have hW : modeSourceNorm 12 1 (carrierMeanMode W) ≤ L + ENNReal.ofReal e := by
    rw [show carrierMeanMode W = carrierMeanMode U + carrierMeanMode (W-U) by
      funext l k
      by_cases hl : l = 0
      · simp [carrierMeanMode,hl]
      · simp [carrierMeanMode,hl]]
    exact (modeSourceNorm_add_le 12 le_rfl _ _).trans (add_le_add hMean hErr)
  simpa only [ENNReal.toReal_add hL.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal he.le] using
    carrierCut_axis_mean_source_le_of_zeroMode n F (ENNReal.add_lt_top.mpr ⟨hL,ENNReal.ofReal_lt_top⟩)
      hW x i d hd

/-- Express the higher cutoff forcing premise in terms of the actual
divided acceleration and the original, fixed spatial entrance rates. -/
theorem eventually_carrierCompressed_axis_source_le_of_actual_unprojected_mean
    {e : ℝ} (he : 0 < e) {G L : ℝ≥0∞} (hG : G < ∞) (hL : L < ∞) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
        (s : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (v₀ : ReducedRate → CylinderL2) (j : ReducedComponent),
      let m := cylinderMassSource M s (configurationSources s n a u)
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let T := ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j))
      let g := (∑ b : Axis, cylinderCutDerivative Q n b (u (.inr (b.succ,j)))) - T
      let U := f-g
      ‖m‖ ≤ 1/2 →
      eLpNorm (cylinderWeightedMode 15 (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G →
      eLpNorm (cylinderWeightedMode 15 (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤ G →
      modeSourceNorm 12 1 (carrierMeanMode (fun l k => U (l,k))) ≤ L →
      ∀ x i (d : ℕ), d ≤ 11 →
      let H := fun _ : ℝ => carrierCutAxisJet n i d
        (cylinderCompressedWaveForcing P M s n Q a u j + T)
      let N := ‖(auxFourierNormalization : ℂ)‖
      |carrierRealMean n H 0 x| ≤ N*(L.toReal+e) ∧
        ‖carrierCutRealMeanGradient n H (0,x)‖ ≤ 3*(N*(L.toReal+e)) := by
  filter_upwards [eventually_carrierCompressed_axis_mean_source_le he hG hL] with n hn
  intro c P M s Q a u v₀ j m f T g U hm hf hU hMean x i d hd H N
  have h := hn m f g hm hf hU hMean x i d hd
  have hF :
      Ring.inverse (cylinderTimeBlock n m) (cylinderCut n (f+cylinderConvolution m f)) - g =
        cylinderCompressedWaveForcing P M s n Q a u j + T := by
    simp only [cylinderCompressedWaveForcing,cylinderCompressedField,cylinderBeforeDivision,Fin.cases_zero]
    change _ - (_ - T) = _ - _ + T
    abel
  simpa only [hF,H,N] using h

end QG.Scalar.Geometry.AuxiliaryPrice
