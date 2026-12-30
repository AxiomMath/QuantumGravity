import QG.Scalar.Geometry.CalibrationNative.CalibrationComovingFibre
import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationResidualPower
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Integration.Calibration.SelectedCutCenterWeights

/-! Weighted ordinary center of the literal macroscopic Weyl word. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel Boson Removal QG.Scalar.Fields QG.Scalar.Geometry
open private tensor tensor_mem tensor_sq from QG.Boson.PlaneSquare
open private integral_mul_le_sqrt from QG.Boson.TripleBound
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private labelWeight_nonneg labelWeight_ge_one labelWeight_mono weightAmp_budget
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weighted_configuration_even pair_move_weight
  from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
open private normAmp_configuration from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private amp_density_integral from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private weighted_amp_smul normAmp_smul_eq bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false

private theorem calibration_weightedPair_bound (m : ℕ) (W₂ : Space3 → ℝ) (hW₂m : Measurable W₂)
    (hW₂ : ∀ k, 1 ≤ W₂ k) {F : MomentumPair → ℂ}
    {C : ℝ} (hC : 0 ≤ C)
    (hF : MemLp (fun p => F p * (labelWeight m p.1 : ℂ) * (W₂ p.2 : ℂ)) 2 volume)
    (hPrice : (∫ p, ‖F p * (labelWeight m p.1 : ℂ) * (W₂ p.2 : ℂ)‖^2) ≤ C^2)
    {w : Space3 → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∀ k, w k ≤ labelWeight m k)
    (u u' v : realFrameSpace)
    (hu : frameRep u' =ᵐ[volume] weightAmp w (frameRep u))
    (a b : Component) :
    ‖∫ p, F p * frameRep u' p.1 a * frameRep v p.2 b‖ ≤ C * ‖u‖ * ‖v‖ := by
  let W (p : MomentumPair) := F p * (labelWeight m p.1 : ℂ) * (W₂ p.2 : ℂ)
  let T := tensor (fun k => frameRep u k a) (fun k => frameRep v k b)
  let J (p : MomentumPair) := F p * frameRep u' p.1 a * frameRep v p.2 b
  have hT : MemLp T 2 volume := tensor_mem ((frameRep_real u).1.1 a) ((frameRep_real v).1.1 b)
  have hf : AEStronglyMeasurable F (volume : Measure MomentumPair) := by
    have he : F = fun p : MomentumPair => W p *
        (((labelWeight m p.1)⁻¹ : ℝ) : ℂ) * (((W₂ p.2)⁻¹ : ℝ) : ℂ) := by
      funext p
      have hne (k : Space3) : labelWeight m k ≠ 0 := (zero_lt_one.trans_le (labelWeight_ge_one m k)).ne'
      simp only [W, Complex.ofReal_inv]
      have hne₂ : W₂ p.2 ≠ 0 := (zero_lt_one.trans_le (hW₂ p.2)).ne'
      field_simp [hne p.1, hne₂]
    rw [he]
    exact (hF.aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp
      (((LabelBounds.measurable_labelWeight m).comp measurable_fst).inv)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.measurable.comp
        ((hW₂m.comp measurable_snd).inv)).aestronglyMeasurable
  have hJ : AEStronglyMeasurable J volume :=
    (hf.mul (((frameRep_real u').1.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)).mul
      (((frameRep_real v).1.1 b).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hPoint : ∀ᵐ p ∂(volume : Measure MomentumPair), ‖J p‖ ≤ ‖W p‖ * ‖T p‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with p hp
    simp only [J, W, T, tensor, hp, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hw₀ _), Real.norm_of_nonneg (labelWeight_nonneg _ _),
      Real.norm_of_nonneg (zero_le_one.trans (hW₂ _))]
    calc
      _ = ‖F p‖ * w p.1 * (‖frameRep u p.1 a‖ * ‖frameRep v p.2 b‖) := by ring
      _ ≤ ‖F p‖ * (labelWeight m p.1 * W₂ p.2) *
          (‖frameRep u p.1 a‖ * ‖frameRep v p.2 b‖) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
        exact (hw₁ _).trans (le_mul_of_one_le_right (labelWeight_nonneg _ _) (hW₂ _))
      _ = _ := by ring
  have hM : Integrable (fun p => ‖W p‖ * ‖T p‖) volume := hF.norm.integrable_mul hT.norm
  have hI := hM.mono' hJ hPoint
  have hT₂ : (∫ p, ‖T p‖^2) ≤ (‖u‖ * ‖v‖)^2 := by
    dsimp only [T]
    rw [tensor_sq, mul_pow]
    refine mul_le_mul ?_ ?_ (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    · rw [← frame_normAmp u]
      exact component_sq_le a (frameRep_real u).1
    · rw [← frame_normAmp v]
      exact component_sq_le b (frameRep_real v).1
  calc
    _ ≤ ∫ p, ‖J p‖ := norm_integral_le_integral_norm J
    _ ≤ ∫ p, ‖W p‖ * ‖T p‖ := integral_mono_ae hI.norm hM hPoint
    _ ≤ Real.sqrt (∫ p, ‖W p‖^2) * Real.sqrt (∫ p, ‖T p‖^2) :=
      integral_mul_le_sqrt hF.norm hT.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ C * (‖u‖ * ‖v‖) := by
      exact mul_le_mul (by simpa only [Real.sqrt_sq hC] using Real.sqrt_le_sqrt hPrice)
        (by simpa only [Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))] using
          Real.sqrt_le_sqrt hT₂) (Real.sqrt_nonneg _) hC
    _ = _ := by ring

private theorem calibration_weightedFrame_of_config (u v : realFrameSpace) (w : Space3 → ℝ)
    (h : configuration v =ᵐ[volume] weightAmp w (configuration u)) :
    frameRep v =ᵐ[volume] weightAmp w (frameRep u) := by
  filter_upwards [h] with k hk
  funext i
  have hi := congrFun hk i
  by_cases hs : i = sc
  · subst i
    simp only [configuration, undoScalar, ite_true, weightAmp, Pi.smul_apply,
      smul_eq_mul] at hi
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    simpa only [mul_left_comm] using hi
  · simpa [configuration, undoScalar, hs, weightAmp] using hi

private theorem calibration_weighted_norm_of_tests (m : ℕ) (r : realFrameSpace)
    (hrW : Amplitude (weightAmp (labelWeight m) (configuration r))) {C : ℝ} (hC : 0 ≤ C)
    (hTest : ∀ (u u' : realFrameSpace) (w : Space3 → ℝ),
      (∀ k, 0 ≤ w k) → (∀ k, w k ≤ labelWeight m k) →
      frameRep u' =ᵐ[volume] weightAmp w (frameRep u) → |⟪r,u'⟫_ℝ| ≤ C * ‖u‖) :
    normAmp (weightAmp (labelWeight m) (configuration r)) ≤ C := by
  let W := labelWeight m
  let a := weightAmp W (configuration r)
  let w (n : ℕ) (k : Space3) := min (n : ℝ) (W k)
  have hW (k : Space3) : 0 < W k := zero_lt_one.trans_le (labelWeight_ge_one m k)
  have hw₀ (n : ℕ) (k : Space3) : 0 ≤ w n k := le_min (Nat.cast_nonneg _) (hW k).le
  have hw₁ (n : ℕ) (k : Space3) : w n k ≤ W k := min_le_right _ _
  have hEven : ∀ k : Space3, W (-k) = W k := by
    intro k
    simp [W, labelWeight]
  obtain ⟨v, hv⟩ := weighted_configuration_even r hEven hrW
  have hNorm : normAmp a = ‖v‖ := (normAmp_congr hv.symm).trans (normAmp_configuration v)
  have ha (n : ℕ) : Amplitude (weightAmp (w n) (configuration v)) := by
    have hm : Measurable (w n) := measurable_const.min (LabelBounds.measurable_labelWeight m)
    have hOne : Amplitude (weightAmp (fun _ => 1) (configuration v)) := by
      convert config_valid v using 1
      funext k i
      simp [weightAmp]
    refine (weightAmp_budget (config_valid v) hm hOne (Nat.cast_nonneg n) ?_).1
    intro k
    rw [abs_of_nonneg (hw₀ n k)]
    simpa only [abs_one, mul_one] using (min_le_left (n : ℝ) (W k))
  choose u hu using fun n => weighted_configuration_even v (w := w n)
    (fun k => by simp only [w, hEven]) (ha n)
  let G (n : ℕ) (k : Space3) := (w n k / W k) * ScalarModel.sq a k
  have hSq : Integrable (ScalarModel.sq a) volume :=
    integrable_finsetSum Finset.univ fun i _ => Recognition.sqInt (hrW.1 i)
  have hG (n : ℕ) : AEStronglyMeasurable (G n) volume :=
    (((measurable_const.min (LabelBounds.measurable_labelWeight m)).div
      (LabelBounds.measurable_labelWeight m)).aestronglyMeasurable).mul
      hSq.aestronglyMeasurable
  have hGDom (n : ℕ) (k : Space3) : ‖G n k‖ ≤ ScalarModel.sq a k := by
    have hSq₀ : 0 ≤ ScalarModel.sq a k := Finset.sum_nonneg fun i _ => sq_nonneg ‖a k i‖
    rw [show G n k = (w n k / W k) * ScalarModel.sq a k from rfl, norm_mul,
      Real.norm_of_nonneg (div_nonneg (hw₀ n k) (hW k).le),
      Real.norm_of_nonneg hSq₀]
    exact mul_le_of_le_one_left hSq₀
      ((div_le_one (hW k)).mpr (hw₁ n k))
  have hGLim (k : Space3) : Tendsto (fun n => G n k) atTop (𝓝 (ScalarModel.sq a k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈W k⌉₊] with n hn
    have hle : W k ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    simp only [G, w, min_eq_right hle, div_self (hW k).ne', one_mul]
  have hILim : Tendsto (fun n => ∫ k, G n k) atTop (𝓝 (∫ k, ScalarModel.sq a k)) :=
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall hG)
      (.of_forall fun n => .of_forall (hGDom n)) hSq (.of_forall hGLim)
  have hInt (n : ℕ) : ⟪r, u n⟫_ℝ = ∫ k, G n k := by
    have hInner := congrArg Complex.re (config_pair r (u n))
    simp only [Complex.ofReal_re] at hInner
    rw [← hInner]
    suffices he : pairAmp (configuration r) (configuration (u n)) = ((∫ k, G n k : ℝ) : ℂ) by
      rw [he, Complex.ofReal_re]
    rw [pairAmp, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hu n, hv] with k h₁ h₂
    rw [h₁, show weightAmp (w n) (configuration v) k = (w n k : ℂ) • configuration v k from rfl, h₂]
    simp only [G, ScalarModel.sq, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hne (q : Space3) : (W q : ℂ) ≠ 0 := by exact_mod_cast (hW q).ne'
    simp only [a, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hW k).le, mul_pow, Complex.ofReal_div]
    field_simp [hne k]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hLim := le_of_tendsto hILim (Eventually.of_forall fun n => by
    rw [← hInt n]
    exact (le_abs_self _).trans (hTest v (u n) (w n) (hw₀ n) (hw₁ n)
      (calibration_weightedFrame_of_config _ _ _ (hu n))))
  rw [amp_density_integral hrW, hNorm] at hLim
  rw [hNorm]
  by_cases hz : ‖v‖ = 0
  · exact hz.symm ▸ hC
  · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [pow_two] using hLim)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comoving drift of the literal cut Weyl has an arbitrarily small
power loss. The only incident weight needed at order `m` is `2*m+1`. -/
theorem calibrationNativeDrift_weighted {c : Constants} (E : Shear c) (m : ℕ)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (2*m+1)) f) →
      let g := dilate L (L • f)
      let a := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
      Amplitude (weightAmp (labelWeight m) a) ∧
        normAmp (weightAmp (labelWeight m) a) ≤
          C * L^e * normAmp (weightAmp (labelWeight (2*m+1)) f)^2 := by
  obtain ⟨C, hC, hPlanes⟩ := calibrationComoving_weightedPlanes E m he he'
  obtain ⟨_, _, hDrift⟩ := cutWeyl_drift_weightedBudget E m
  let τ := -1 / c.hbar
  let N := (Fintype.card (Spins 3) : ℝ)
  let K := |(-τ)| * (3 * N)
  have hK : 0 ≤ K := by dsimp [K, N]; positivity
  refine ⟨1 + 4 * K * C, by positivity, ?_⟩
  intro L hL f hf hfW g a
  have L₀ := zero_lt_one.trans_le hL
  let U := dilationFrame L₀
  let d := shift g
  let v := U.symm d
  let r₀ := (E.form d).drift τ
  let r := U.symm r₀
  let Q := (E.form d).quadraticPart.pullback U
  let V := normAmp (weightAmp (labelWeight (2*m+1)) f)
  let D := C * L⁻¹ * L^e * normAmp (weightAmp (labelWeight (2*m+1)) (dilate L⁻¹ (frameRep d)))
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hfL := line_valid hf L
  have hg : Amplitude g := dilate_valid L₀ hfL
  have hWide : Amplitude (weightAmp (labelWeight (2*m+1)) (L • f)) := by
    change Amplitude (weightAmp _ ((L : ℂ) • f))
    rw [weighted_amp_smul]
    exact amplitude_smul _ hfW
  obtain ⟨hdW, hdN⟩ := QG.Scalar.Laboratory.areaWick_comoving_shift_labelWeight L₀ hfL _ hWide
  change normAmp (weightAmp _ (dilate L⁻¹ (frameRep d))) ≤ 2 * normAmp (weightAmp _ (L • f)) at hdN
  have hLf : normAmp (weightAmp (labelWeight (2*m+1)) (L • f)) = L * V := by
    change normAmp (weightAmp _ ((L : ℂ) • f)) = _
    rw [weighted_amp_smul, normAmp_smul_eq hfW, Complex.norm_real, Real.norm_of_nonneg L₀.le]
  rw [hLf] at hdN
  obtain ⟨F, hF, hCost⟩ := hPlanes hL d hdW
  have hr : dilate L⁻¹ (configuration r₀) =ᵐ[volume] configuration r := by
    have h := dilate_congr_amp (inv_pos.mpr L₀) (dilationFrame_configuration L₀ r)
    rw [show dilationFrame L₀ r = r₀ from U.apply_symm_apply r₀,
      show dilate L⁻¹ (dilate L (configuration r)) = configuration r by
        simpa only [inv_inv] using dilate_inverse (inv_pos.mpr L₀) (configuration r)] at h
    exact h
  have hrW := labelWeight_dilate_valid m (inv_pos.mpr L₀) (config_valid r₀) (hDrift hg).1
  have hrWEq : weightAmp (labelWeight m) (dilate L⁻¹ (configuration r₀)) =ᵐ[volume]
      weightAmp (labelWeight m) (configuration r) := hr.mono fun k hk => by simp only [weightAmp, hk]
  have hrW' := (amplitude_congr hrWEq).1 hrW
  have hPair (u : realFrameSpace) : ⟪r, u⟫_ℝ = (-τ) * Q.B u v := by
    rw [← U.inner_map_map r u, show U r = r₀ from U.apply_symm_apply r₀]
    change ⟪(-τ) • riesz (E.form d).L, U u⟫_ℝ = (-τ) * (E.form d).B (U u) (U v)
    calc
      _ = (-τ) * ⟪riesz (E.form d).L, U u⟫_ℝ := real_inner_smul_left _ _ _
      _ = (-τ) * (E.form d).L (U u) := by rw [riesz_apply]
      _ = (-τ) * (3 * E.A d d (U u)) := congrArg ((-τ) * ·) (E.form_L d (U u))
      _ = (-τ) * (3 * E.A d (U u) d) := congrArg (fun b => (-τ) * (3 * b)) (E.swap₂ d d (U u))
      _ = _ := congrArg ((-τ) * ·) (by
        rw [show U v = d from U.apply_symm_apply d]
        exact (E.form_B d (U u) d).symm)
  have hTest (u u' : realFrameSpace) (w : Space3 → ℝ) (hw₀ : ∀ k, 0 ≤ w k)
      (hw₁ : ∀ k, w k ≤ labelWeight m k)
      (hw : frameRep u' =ᵐ[volume] weightAmp w (frameRep u)) :
      |⟪r,u'⟫_ℝ| ≤ (K * D * ‖v‖) * ‖u‖ := by
    rw [hPair, hF, abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    have hSum : |∑ i : Spins 3, (∫ p, F i p * frameRep u' p.1 (i 1) * frameRep v p.2 (i 2)).re| ≤
        N * (D * ‖u‖ * ‖v‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Spins 3, D * ‖u‖ * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ => (Complex.abs_re_le_norm _).trans ?_
          exact calibration_weightedPair_bound m (labelWeight m) (LabelBounds.measurable_labelWeight m)
            (labelWeight_ge_one m) hD (hCost i).1 (hCost i).2 hw₀ hw₁ u u' v hw (i 1) (i 2)
        _ = _ := by simp [N, nsmul_eq_mul]
    calc
      _ ≤ |-τ| * (3 * (N * (D * ‖u‖ * ‖v‖))) := by gcongr
      _ = _ := by dsimp only [K]; ring
  have hrNorm := calibration_weighted_norm_of_tests m r hrW' (by positivity) hTest
  have hv : ‖v‖ ≤ 2 * (L * V) := by
    rw [show ‖v‖ = ‖d‖ from U.symm.norm_map d]
    have hNorm := shift_bound hg
    have hEq : normAmp g = L * normAmp f := by
      rw [show g = L • dilate L f from dilate_smul_amp L (L : ℂ) f]
      simpa only [mul_one, abs_of_pos L₀] using normAmp_strength L₀ hf 1
    rw [hEq] at hNorm
    exact hNorm.trans (by gcongr; exact bare_norm_le_weighted hf _ hfW)
  have haEq : weightAmp (labelWeight m) a =ᵐ[volume]
      ((L⁻¹ : ℝ) : ℂ) • weightAmp (labelWeight m) (configuration r) :=
    hrWEq.mono fun k hk => by
      rw [show weightAmp (labelWeight m) a = ((L⁻¹ : ℝ) : ℂ) •
        weightAmp (labelWeight m) (dilate L⁻¹ (configuration r₀)) by
          change weightAmp _ (((L⁻¹ : ℝ) : ℂ) • dilate L⁻¹ (configuration r₀)) = _
          exact weighted_amp_smul _ _ _,
        Pi.smul_apply, hk]
      rfl
  refine ⟨(amplitude_congr haEq).2 (amplitude_smul _ hrW'), ?_⟩
  rw [normAmp_congr haEq, normAmp_smul_eq hrW', Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr L₀.le)]
  calc
    _ ≤ L⁻¹ * (K * D * ‖v‖) := mul_le_mul_of_nonneg_left hrNorm (inv_nonneg.mpr L₀.le)
    _ ≤ L⁻¹ * (K * (C * L⁻¹ * L^e * (2 * (L * V))) * (2 * (L * V))) := by
      have hPrice : 0 ≤ C * L⁻¹ * L^e := by positivity
      have hBound : D ≤ C * L⁻¹ * L^e * (2 * (L * V)) :=
        mul_le_mul_of_nonneg_left hdN hPrice
      have hNonneg : 0 ≤ K * (C * L⁻¹ * L^e * (2 * (L * V))) :=
        mul_nonneg hK (mul_nonneg hPrice (mul_nonneg (by norm_num)
          (mul_nonneg L₀.le (Real.sqrt_nonneg _))))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hBound hK) hv (norm_nonneg _) hNonneg)
        (inv_nonneg.mpr L₀.le)
    _ = 4 * K * C * L^e * V^2 := by field_simp; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg L₀.le e)) (sq_nonneg _)

/-- Weighted ordinary center on the same macroscopic label, with no fixed
annular support premise. -/
theorem calibrationNativeCenter_weighted {c : Constants} (E : Shear c) (m : ℕ)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight m) f) →
      Amplitude (weightAmp (labelWeight (2*m+1)) f) →
      normAmp (weightAmp (labelWeight m) f) ≤ U →
      normAmp (weightAmp (labelWeight (2*m+1)) f) ≤ U →
      let F := weightAmp (labelWeight m) (selectedCutCenter E L (dilate L (L • f)))
      Amplitude F ∧ normAmp F ≤ C * L^e := by
  obtain ⟨C, hC, hDrift⟩ := calibrationNativeDrift_weighted E m he he'
  refine ⟨1 + U + C * U^2, by positivity, ?_⟩
  intro L hL f hf hfW hfW' hfN hfN' F
  obtain ⟨ha, haN⟩ := hDrift hL hf hfW'
  dsimp only [F]
  rw [selectedCutCenter_eq_add_drift E (zero_lt_one.trans_le hL) f, weighted_amp_add]
  refine ⟨amplitude_add hfW ha, (normAmp_add_bound hfW ha).trans ?_⟩
  have hP : 1 ≤ L^e := Real.one_le_rpow hL he.le
  calc
    _ ≤ U + C * L^e * U^2 := by
      exact add_le_add hfN (haN.trans (by gcongr; exact Real.sqrt_nonneg _))
    _ ≤ U * L^e + C * L^e * U^2 := add_le_add_left (le_mul_of_one_le_right hU hP) _
    _ = (U + C * U^2) * L^e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end QG.Scalar.Geometry
