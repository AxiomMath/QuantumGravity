import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanFourierRows

/-! Global traces of the translated bump used for the changed entrance. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 4500000 in
/-- On the entire localized slice, including outside the inner ball,
only the spatial rate acquires a term with the derivative of the bump. -/
theorem CarrierReopenedFourierEntrance.localized_rate_readout
    {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
    {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W)
    (hB : B < ∞) (hW : W < ∞) {o : Space3} (β : ContDiffBump o)
    (j : ReducedComponent) (θ : ℝ) (x : Space3) :
    let V := localCarrierMode (carrierBumpFourier β) (E.config j)
    evalMode Q (localCarrierMode (carrierBumpFourier β) (E.rate (0,j))) θ x =
      (β x : ℂ) * (d4 (carrierField (E.extension θ) j) 0 (τ,x) : ℂ) ∧
    ∀ i : Axis, evalMode Q (phaseModeDerivative Q i V) θ x =
      (β x : ℂ) * (d4 (carrierField (E.extension θ) j) i.succ (τ,x) : ℂ) +
      (fderiv ℝ (β : Space3 → ℝ) x (axis i) : ℂ) * (carrierField (E.extension θ) j (τ,x) : ℂ) := by
  intro V
  refine ⟨?_,?_⟩
  · rw [evalMode_localCarrierMode β (E.rate_measurable _)
      ((E.rate_bound _ 1 (Or.inl rfl)).trans_lt hW), E.rate_read]
  · intro i
    let f := E.config j
    have hf := E.config_measurable j
    have hχ := (carrierBumpFourier β).continuous.measurable
    have hV := localCarrierMode_measurable hχ hf
    have hF := (E.config_bound j).trans_lt hB
    have hFin : modeSourceNorm 1 1 f < ∞ :=
      (modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt hF
    obtain ⟨K,hK,hLocal⟩ := exists_reopenedLocalized_fourier_entrance β.rIn_pos β.rIn_lt_rOut
    have hLocFin : modeSourceNorm 1 1 V < ∞ :=
      (modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt
        (((hLocal o β rfl rfl E hB hW).2.2.2.2.1 j 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK hB))
    have hFI := phaseFrequencyIntegrable_of_modeNorm hf hFin
    have hVI := phaseFrequencyIntegrable_of_modeNorm hV hLocFin
    have hFM := phaseFrequency_firstMoment Q hf hFin
    have hVM := phaseFrequency_firstMoment Q hV hLocFin
    have hb : HasFDerivAt (fun y : Space3 => (β y : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (β : Space3 → ℝ) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (((β.contDiff : ContDiff ℝ 1 (β : Space3 → ℝ)).differentiable one_ne_zero) x).hasFDerivAt
    have hd : HasFDerivAt (evalMode Q f θ) (fderiv ℝ (evalMode Q f θ) x) x :=
      ((contDiff_one_evalMode Q θ hf hFI hFM).differentiable one_ne_zero x).hasFDerivAt
    have he : evalMode Q V θ = fun y => (β y : ℂ) * evalMode Q f θ y :=
      funext fun y => evalMode_localCarrierMode β hf hF Q θ y
    rw [← fderiv_evalMode_apply_axis Q θ x i hV hVI hVM, he]
    change fderiv ℝ ((fun y : Space3 => (β y : ℂ)) * evalMode Q f θ) x (axis i) = _
    rw [(hb.mul hd).fderiv]
    change (β x : ℂ) * fderiv ℝ (evalMode Q f θ) x (axis i) +
      evalMode Q f θ x * (fderiv ℝ (β : Space3 → ℝ) x (axis i) : ℂ) = _
    rw [fderiv_evalMode_apply_axis Q θ x i hf hFI hFM,
      evalMode_congr_ae Q θ x (fun l => (E.spatial_rate hB hW i j l).symm), E.rate_read]
    have hRead : evalMode Q f θ x = _ := E.config_read θ x j
    rw [hRead]
    ring

open private carrierBump_deriv_mode_norm_eq cutoff_deriv_norm_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial
open private evalMode_change_carrier from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

private theorem exists_carrierBump_directional_derivative_le {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
      ∀ x (i : Axis), |fderiv ℝ (β : Space3 → ℝ) x (axis i)| ≤ D := by
  let β₀ : ContDiffBump (0 : Space3) := ⟨rIn,rOut,hIn,hOut⟩
  let J i := modeSourceNorm 0 1 (spatialCutMode (carrierCutDerivative i (carrierBumpFourier β₀)))
  let D := (‖(auxFourierNormalization : ℂ)‖ₑ * ∑ i, J i).toReal
  have hJ : (∑ i, J i) < ∞ := ENNReal.sum_lt_top.mpr fun i _ => cutoff_deriv_norm_lt_top β₀ 0 1 i
  refine ⟨D,ENNReal.toReal_nonneg,?_⟩
  intro o β hi ho x i
  let χ := carrierBumpFourier β
  let f := spatialCutMode χ
  have hf := spatialCutMode_measurable χ.continuous.measurable
  have h₁ := (carrierBumpFourier_weighted_memLp β 1 1).eLpNorm_lt_top
  have hF : modeSourceNorm 1 1 f < ∞ := by
    rw [spatialCutMode_norm]
    exact h₁
  have hRead : evalMode 0 f 0 = fun y => (β y : ℂ) := funext (evalMode_carrierBump β 0 0)
  have hd : HasFDerivAt (fun y : Space3 => (β y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (β : Space3 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (((β.contDiff : ContDiff ℝ 1 (β : Space3 → ℝ)).differentiable one_ne_zero) x).hasFDerivAt
  have he := fderiv_evalMode_apply_axis 0 0 x i hf (phaseFrequencyIntegrable_of_modeNorm hf hF)
    (phaseFrequency_firstMoment 0 hf hF)
  rw [hRead,hd.fderiv] at he
  change (fderiv ℝ (β : Space3 → ℝ) x (axis i) : ℂ) = _ at he
  have hef : phaseModeDerivative 0 i f = spatialCutMode (carrierCutDerivative i χ) := by
    funext l ξ
    by_cases hl : l = 0
    · subst l
      simp [phaseModeDerivative,f,spatialCutMode,carrierCutDerivative,auxModeMultiplier_eq_shifted,shiftedFrequency]
    · simp [phaseModeDerivative,f,spatialCutMode,hl]
  have hPrice := evalMode_enorm_le (s := 0) 0 0 x (fun l => (phaseModeDerivative_measurable 0 i hf l).aestronglyMeasurable)
  rw [hef, carrierBump_deriv_mode_norm_eq β β₀ hi ho] at hPrice
  have hEnorm (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ D from ENNReal.toReal_nonneg),
    ENNReal.ofReal_toReal (ENNReal.mul_lt_top enorm_lt_top hJ).ne, ← Real.norm_eq_abs,
    ofReal_norm, ← hEnorm,he,hef]
  exact hPrice.trans (mul_le_mul_right (Finset.single_le_sum (f := J) (fun _ _ => bot_le) (Finset.mem_univ i)) _)

set_option maxHeartbeats 5000000 in
/-- In the sharp physical rate and phase bounds, translating the bump
costs only a small configuration and its phase derivative. -/
theorem exists_eventually_reopenedLocalized_sharp_value_phase {rIn rOut C E₀ α : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) (hC : 0 ≤ C) (hE₀ : 0 ≤ E₀) (hα : α < 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ S : ℝ in atTop,
    ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
    ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
      {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W),
    B ≤ ENNReal.ofReal (E₀*S^α*weakScale S^2) → W < ∞ →
    (∀ θ x (k : ReducedRate), |d4 (carrierField (E.extension θ) k.2) k.1 (τ,x)| ≤ C*weakScale S ∧
      ∃ D, HasDerivAt (fun φ => d4 (carrierField (E.extension φ) k.2) k.1 (τ,x)) D θ ∧
        |D| ≤ C*weakScale S) →
    ∀ (k : ReducedRate) θ x,
      let V := localCarrierMode (carrierBumpFourier β) (E.config k.2)
      let G : ModeDensity := Fin.cases (motive := fun _ => ModeDensity)
        (localCarrierMode (carrierBumpFourier β) (E.rate (0,k.2)))
        (fun i => phaseModeDerivative Q i V) k.1
      |(evalMode 0 G θ x).re| ≤ A*weakScale S ∧
      |(evalMode 0 (angularModeDerivative G) θ x).re| ≤ A*weakScale S := by
  obtain ⟨D,hD,hBump⟩ := exists_carrierBump_directional_derivative_le hIn hOut
  obtain ⟨K,hK,hLocal⟩ := exists_reopenedLocalized_fourier_entrance hIn hOut
  let N := ‖(auxFourierNormalization : ℂ)‖
  let A := C + D*(N*E₀)
  have hSmall := (tendsto_weakScale_power (b := α) (by linarith)).eventually_le_const zero_lt_one
  refine ⟨A,add_nonneg hC (mul_nonneg hD (mul_nonneg (norm_nonneg _) hE₀)),?_⟩
  filter_upwards [hSmall,eventually_ge_atTop (1 : ℝ)] with S hSmall hS
  intro o β hi ho c Q t τ v Z a B W E hB hW hSharp k θ x V G
  let μ := weakScale S
  have hμ := weakScale_nonneg hS
  have hBfin := hB.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_,hGm,_,_,_,hGPrice,_⟩ := hLocal o β hi ho E hBfin hW
  have hG₁ : modeSourceNorm 1 1 G < ∞ :=
    (modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans_lt
      ((hGPrice k 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr ⟨hBfin,hW⟩)))
  let φ := θ-Q*x 2
  let u η := d4 (carrierField (E.extension (η-Q*x 2)) k.2) k.1 (τ,x)
  let F := E.config k.2
  let w η := (evalMode 0 F η x).re
  have hF₁ : modeSourceNorm 1 1 F ≤ B :=
    (modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans (E.config_bound k.2)
  have hw := hasDerivAt_evalMode_angular_re (E.config_measurable k.2) (hF₁.trans_lt hBfin) θ x
  have hBound {f : ModeDensity} (hf : ∀ l, Measurable (f l)) (hfB : modeSourceNorm 0 1 f ≤ B) :
      |(evalMode 0 f θ x).re| ≤ N*E₀*μ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have h := (evalMode_enorm_le 0 θ x (fun l => (hf l).aestronglyMeasurable)).trans
      (mul_le_mul_right (hfB.trans hB) _)
    rw [show ‖(auxFourierNormalization : ℂ)‖ₑ = ENNReal.ofReal N by dsimp only [N]; rw [ofReal_norm],
      ← ofReal_norm, ← ENNReal.ofReal_mul (show 0 ≤ N from norm_nonneg _)] at h
    have hR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    refine hR.trans ?_
    have h := mul_le_mul_of_nonneg_right hSmall (mul_nonneg (mul_nonneg (norm_nonneg (auxFourierNormalization : ℂ)) hE₀) hμ)
    dsimp only [N,μ] at h ⊢
    nlinarith only [h]
  have hw₀ := hBound (E.config_measurable k.2)
    ((modeSourceNorm_order_mono (by decide : 0 ≤ 1) 1 _).trans hF₁)
  have hw₁ := hBound (fun l => measurable_const.mul (E.config_measurable k.2 l))
    ((modeSourceNorm_angularModeDerivative_le (E.config_measurable k.2)).trans hF₁)
  obtain ⟨hu₀,d,hd,hu₁⟩ := hSharp φ x k
  have hu : HasDerivAt u d θ := by
    simpa only [u,φ,mul_one,Function.comp_def,id_eq] using hd.comp θ ((hasDerivAt_id' θ).sub_const (Q*x 2))
  let b := β x
  have hb : 0 ≤ b := β.nonneg
  have hb₁ : b ≤ 1 := β.le_one
  let R : ℝ := Fin.cases 0 (fun i => fderiv ℝ (β : Space3 → ℝ) x (axis i)) k.1
  have hR : |R| ≤ D := by
    dsimp only [R]
    generalize k.1 = l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa only [Fin.cases_zero,abs_zero] using hD
    · exact hBump o β hi ho x i
  have hRead (η : ℝ) : (evalMode 0 G η x).re = b*u η + R*w η := by
    have he (f : ModeDensity) := evalMode_change_carrier Q 0 η x f
    simp only [zero_mul,add_zero] at he
    have h := E.localized_rate_readout hBfin hW β k.2 (η-Q*x 2) x
    dsimp only [G,R,u]
    generalize k.1 = l
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [Fin.cases_zero,Fin.cases_zero,← he, h.1]
      simp [b,Complex.mul_re]
    · rw [Fin.cases_succ,Fin.cases_succ,← he, h.2 i]
      have hv : (carrierField (E.extension (η-Q*x 2)) k.2 (τ,x) : ℂ) = evalMode 0 F η x :=
        (E.config_read _ _ _).symm.trans (he F)
      rw [hv]
      simp [b,w,Complex.mul_re]
  have hDeriv := hasDerivAt_evalMode_angular_re (hGm k) hG₁ θ x
  have hDeriv' : HasDerivAt (fun η => (evalMode 0 G η x).re)
      (b*d + R*(evalMode 0 (angularModeDerivative F) θ x).re) θ :=
    ((hu.const_mul b).add (hw.const_mul R)).congr_of_eventuallyEq (.of_forall (fun η => by simpa only [Pi.add_apply] using hRead η))
  have hBill (p q : ℝ) (hp : |p| ≤ C*μ) (hq : |q| ≤ N*E₀*μ) : |b*p+R*q| ≤ A*μ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hb]
    calc
      _ ≤ 1*(C*μ) + D*(N*E₀*μ) := add_le_add (mul_le_mul hb₁ hp (abs_nonneg _) zero_le_one)
        (mul_le_mul hR hq (abs_nonneg _) hD)
      _ = _ := by dsimp only [A]; ring
  rw [hRead θ,hDeriv.unique hDeriv']
  exact ⟨hBill _ _ hu₀ hw₀,hBill _ _ hu₁ hw₁⟩

end QG.Scalar.Geometry.AuxiliaryPrice
