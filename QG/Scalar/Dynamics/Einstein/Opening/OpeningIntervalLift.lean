import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadBounds
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalVolume

/-! Transfer the laboratory pairing estimate to the physical energy
restriction of the comoving Newton shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile profile_edges)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private labelWeight_nonneg labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private middle_stage_log from QG.Scalar.Dynamics.Einstein.Rotations.MiddleDyadicPrice
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private theorem opening_interval_lift_center {c : Constants} {N : ℕ}
    (w : SplittingWindows N c) (i : ℕ) {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (hUnit : normAmp (weightAmp (labelWeight 2) f) ≤ 1) :
    let R := idealColourCutRadius w i
    let X := idealColourLocalCenter w i (dilate L (L • f))
    Real.sqrt R * normAmp X ^ 2 ≤ 36 * L^(5/2 : ℝ) := by
  intro R X
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hX₀ : 0 ≤ normAmp X := Real.sqrt_nonneg _
  have hPow : Real.sqrt L * L^2 = L^(5/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    norm_num
  rcases le_total R L with hRL | hLR
  · have hX : normAmp X ≤ L := (opening_local_center w i hL hf).2.trans
      (mul_le_of_le_one_right hL.le (opening_unit_amplitude hf (hw 2) hUnit))
    calc
      _ ≤ Real.sqrt L * L^2 :=
        mul_le_mul (Real.sqrt_le_sqrt hRL) (pow_le_pow_left₀ hX₀ hX _) (sq_nonneg _) (by positivity)
      _ ≤ _ := hPow.le.trans (le_mul_of_one_le_left (Real.rpow_nonneg hL.le _) (by norm_num))
  have hF : normAmp (weightAmp (labelWeight 0) f) ≤ 1 := by
    apply le_trans _ hUnit
    apply normAmp_le_of_component_le (hw 0) (hw 2)
    intro k a
    simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (labelWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (labelWeight_mono (by decide) k) (norm_nonneg _)
  have hRatio : 0 < L/R := div_pos hL hR
  have hRatio₁ : L/R ≤ 1 := (div_le_one hR).mpr hLR
  have hX : normAmp X ≤ 6 * L * (L/R)^(3/4 : ℝ) := calc
    _ ≤ L * (6*L/R)^(3/4 : ℝ) * normAmp (weightAmp (labelWeight 0) f) :=
      (newton_cubic_local_center w i hL hf (hw 0)).trans_eq (by ring)
    _ ≤ L * (6*L/R)^(3/4 : ℝ) := mul_le_of_le_one_right (by positivity) hF
    _ = L * ((6:ℝ)^(3/4 : ℝ) * (L/R)^(3/4 : ℝ)) := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) hRatio.le]
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm (6:ℝ) L]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hL.le)
        (Real.rpow_nonneg hRatio.le _)
  have hRatioPow : Real.sqrt R * (L/R)^(3/2 : ℝ) = Real.sqrt L * (L/R) := by
    rw [show (3/2 : ℝ) = 1/2+1 by norm_num, Real.rpow_add hRatio, Real.rpow_one,
      ← Real.sqrt_eq_rpow, ← mul_assoc, ← Real.sqrt_mul hR.le, mul_div_cancel₀ _ hR.ne']
  calc
    _ ≤ Real.sqrt R * (6*L*(L/R)^(3/4 : ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX₀ hX _) (Real.sqrt_nonneg _)
    _ = 36 * L^2 * (Real.sqrt R * (L/R)^(3/2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hRatio.le,
        show (3/4 : ℝ) * (2 : ℕ) = 3/2 by norm_num]
      ring
    _ = 36 * L^(5/2 : ℝ) * (L/R) := by rw [hRatioPow, ← mul_assoc, mul_assoc 36, mul_comm (L^2), hPow]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hRatio₁

private theorem opening_interval_lift_volume {L : ℝ} (hL : 0 < L) {S : Set Space3}
    (hS : MeasurableSet S) (hFin : volume S < ⊤) :
    let T := (fun k : Space3 => L • k) ⁻¹' S
    volume T < ⊤ ∧ Real.sqrt (volume.real T) = L^(-3/2 : ℝ) * Real.sqrt (volume.real S) := by
  intro T
  have hMeas : Measurable (fun k : Space3 => L • k) := by fun_prop
  have hVol : volume T = ENNReal.ofReal ((L^3)⁻¹) * volume S := calc
    _ = (volume.map (fun k : Space3 => L • k)) S := (Measure.map_apply hMeas hS).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul volume hL.ne', finrank_euclideanSpace_fin,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hL.le _)),
        Measure.smul_apply, smul_eq_mul]
  refine ⟨by rw [hVol]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFin, ?_⟩
  simp only [measureReal_def]
  rw [hVol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul hL.le, ← Real.rpow_neg hL.le]
  norm_num

private theorem opening_interval_lift_stage {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} (hw : Scheduled W j₀ w) :
    ∀ᶠ L : ℝ in atTop, ∀ i : ℕ, idealColourCutRadius w i ≤ L^32 →
      wickVertexDyadicStageLength (w.J i)^3 ≤ L^(1/10 : ℝ) := by
  have ht : Tendsto (fun L : ℝ => L^32) atTop atTop := tendsto_pow_atTop (by decide : (32:ℕ) ≠ 0)
  have hSlow : ∀ᶠ R : ℝ in atTop, scaleCost R^3 ≤ R^(1/320 : ℝ) := by
    simpa only [mul_one, one_mul] using
      scaleCost_pow_eventually_le one_pos (by norm_num : (0:ℝ) < 1/320) one_pos 3
  filter_upwards [ht.eventually W.slow, ht.eventually hSlow, eventually_ge_atTop (1 : ℝ)]
    with L hW hScale hOne i hi
  have hJ : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hIndex : w.J i ≤ (W.stage (L^32) : ℝ) := by
    rw [hw.index]
    exact Nat.cast_le.mpr (W.increasing hi)
  have hLogJ := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hJ)
  have hLog := Real.log_le_log (by positivity : 0 < 1+L^32)
    (show 1 + L^32 ≤ 2+L^32 by linarith)
  have hLength : wickVertexDyadicStageLength (w.J i) ≤ scaleCost (L^32) := by
    unfold scaleCost
    have hW' : (W.stage (L^32) : ℝ) ≤ 1 + Real.log (1+L^32) := hW
    linarith only [middle_stage_log hJ, hLogJ, hIndex, hW', hLog]
  calc
    _ ≤ scaleCost (L^32)^3 := pow_le_pow_left₀
      (zero_le_one.trans (idealColourCut_stage w i).1) hLength _
    _ ≤ (L^32)^(1/320 : ℝ) := hScale
    _ = _ := by rw [← Real.rpow_natCast_mul (zero_le_one.trans hOne)]; norm_num

/-- The localized laboratory pairing bound controls the same physical
energy interval after undoing the dilation. -/
theorem opening_velocity_interval_of_pair {c : Constants} {N j₀ : ℕ} {W : Windows}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} (hw : Scheduled W j₀ w)
    (hPair : ∃ K ≥ (0:ℝ), ∀ {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
      (i : ℕ) {X a : Amp} (hX : Amplitude X) (_ha : Amplitude a) {T : Set Space3},
      MeasurableSet T → volume T < ⊤ →
      (∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ T ↔ l ∈ T)) →
      (∀ k ∉ T, a k = 0) →
      ‖pairAmp a (idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX)‖ ≤
        K * wickVertexDyadicStageLength (w.J i)^3 * Real.sqrt (idealColourCutRadius w i) *
          Real.sqrt (volume.real T) * normAmp a * (normAmp X)^2) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (i : ℕ),
      L^(98/100:ℝ) ≤ idealColourCutRadius w i → idealColourCutRadius w i ≤ L^32 →
      ∀ {f : Amp} (hf : Amplitude f), (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ 1 →
      ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ L^(1/100:ℝ) → hi-lo ≤ L^(-1/3:ℝ) →
      normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator (toEnergy c (newtonCubicVelocity C w i hL hf))) ≤
        L*L^(-1/100:ℝ) := by
  obtain ⟨K, hK, hPair⟩ := hPair
  let A := 36 * K * Real.sqrt c.mass
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [opening_interval_volume c, opening_interval_lift_stage hw,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/40)).eventually_ge_atTop A]
    with L hVol hSlow hLarge hL i _hLoR hHiR f hf hW hUnit lo hi hlo hOrder hHi hWidth
  have hL₀ := zero_lt_one.trans_le hL
  let S := (legEnergy c) ⁻¹' Icc lo hi
  let T := (fun k : Space3 => L • k) ⁻¹' S
  let X := dilate L (L • f)
  let hX : Amplitude X := dilate_valid hL₀ (line_valid hf L)
  let Z := idealColourLocalCenter w i X
  let hZ : Amplitude Z := (idealColourLocalCenter_amplitude w i hX).1
  let g := idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX
  let gZ := idealColourVelocity completedSectors c (newtonCubicBlock C w i) hZ
  let a := T.indicator g
  let u := wickVertexDyadicStageLength (w.J i)
  let R := idealColourCutRadius w i
  have hu : 0 ≤ u := zero_le_one.trans (idealColourCut_stage w i).1
  have hg : Amplitude g := idealColourVelocity_amplitude completedSectors c _ hX
  have hLocal : g =ᵐ[volume] gZ :=
    (idealColourVelocity_shell_local C (ramp c) (profile c)
      (profile_edges c).1 (profile_edges c).2 w completedSectors i
      (newtonCubicContact C w i) (newton_cubic_contacts C w i) hX).2.1
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have hT : MeasurableSet T := hS.preimage (by fun_prop)
  have hRadial (k l : Space3) (hk : ‖k‖ = ‖l‖) : k ∈ T ↔ l ∈ T := by
    simp only [T, S, mem_preimage, legEnergy, norm_smul, hk]
  obtain ⟨hFinS, hSmallS⟩ := hVol lo hi hlo hOrder hHi hWidth
  obtain ⟨hFinT, hSmallT⟩ := opening_interval_lift_volume hL₀ hS hFinS
  have ha : Amplitude a := amplitude_indicator hg hT
  have hSelf : pairAmp a a = pairAmp a gZ := by
    apply integral_congr_ae
    filter_upwards [hLocal] with k hk
    by_cases hkT : k ∈ T <;> simp [a, hkT, hk]
  have hA : normAmp a ≤ K * u^3 * Real.sqrt (volume.real T) * (Real.sqrt R * (normAmp Z)^2) := by
    have h := hPair C w i hZ ha hT hFinT hRadial (fun k hk => indicator_of_notMem hk g)
    change ‖pairAmp a gZ‖ ≤ _ at h
    rw [← hSelf, pair_norm_sq ha, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ normAmp a from Real.sqrt_nonneg _)] at h
    by_cases hz : normAmp a = 0
    · rw [hz]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK (pow_nonneg hu _)) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    · have hCancel : normAmp a * normAmp a ≤
          (K * u^3 * Real.sqrt (volume.real T) * (Real.sqrt R * normAmp Z^2)) * normAmp a := calc
        _ = normAmp a ^ 2 := (pow_two _).symm
        _ ≤ K * u^3 * Real.sqrt R * Real.sqrt (volume.real T) * normAmp a * normAmp Z^2 := h
        _ = _ := by ring
      exact le_of_mul_le_mul_right hCancel (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz))
  let b := dilate L⁻¹ g
  have hb : Amplitude b := dilate_valid (inv_pos.mpr hL₀) hg
  have hCut : S.indicator b = dilate L⁻¹ a := by
    funext k j
    have hMem : L⁻¹ • k ∈ T ↔ k ∈ S := by
      change L • (L⁻¹ • k) ∈ S ↔ k ∈ S
      rw [smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk]
      change _ * g (L⁻¹ • k) j = _ * T.indicator g (L⁻¹ • k) j
      rw [indicator_of_mem (hMem.mpr hk)]
    · rw [indicator_of_notMem hk]
      change (0:ℂ) = _ * T.indicator g (L⁻¹ • k) j
      rw [indicator_of_notMem (mt hMem.mp hk), Pi.zero_apply, mul_zero]
  let p (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hp : Measurable p := by unfold p; fun_prop
  have hpBound (k : Space3) (hk : k ∈ S) : |p k| ≤ Real.sqrt c.mass * L^(1/200 : ℝ) := by
    have hh : c.hbar * ‖k‖ / c.mass ≤ hi := hk.2
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt ((L^(1/100 : ℝ))*c.mass) :=
        Real.sqrt_le_sqrt (by
          simpa only [div_mul_cancel₀ _ hm.ne'] using mul_le_mul_of_nonneg_right (hh.trans hHi) hm.le)
      _ = _ := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hL₀.le _), mul_comm, Real.sqrt_eq_rpow (L^(1/100 : ℝ)),
          ← Real.rpow_mul hL₀.le, show (1/100 : ℝ) * (1/2) = 1/200 by norm_num]
  have hWeight := (pulse_weight_indicator (amplitude_indicator hb hS) hS hp
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hL₀.le _)) hpBound).2
  have hWeighted : weightAmp p (S.indicator (S.indicator b)) = S.indicator (toEnergy c b) := by
    funext k j
    by_cases hk : k ∈ S <;>
      simp [p, weightAmp, toEnergy, weightedAmp, hk, Complex.real_smul]
  rw [hWeighted, hCut, normAmp_dilate (inv_pos.mpr hL₀)] at hWeight
  have hSqrtS : Real.sqrt (volume.real S) ≤ L^(-3/20 : ℝ) := by
    refine (Real.sqrt_le_sqrt hSmallS).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL₀.le]
    norm_num
  have hVolPrice : Real.sqrt (volume.real T) ≤ L^(-33/20 : ℝ) := by
    rw [hSmallT]
    refine (mul_le_mul_of_nonneg_left hSqrtS (Real.rpow_nonneg hL₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hL₀]
    norm_num
  have hCenter : Real.sqrt R * normAmp Z ^ 2 ≤ 36 * L^(5/2 : ℝ) :=
    opening_interval_lift_center w i hL₀ hf hW hUnit
  have hMain : normAmp a ≤ K * L^(1/10 : ℝ) * L^(-33/20 : ℝ) * (36 * L^(5/2 : ℝ)) := by
    refine hA.trans ?_
    gcongr
    exact hSlow i hHiR
  change normAmp (S.indicator (toEnergy c b)) ≤ _
  calc
    _ ≤ (Real.sqrt c.mass * L^(1/200 : ℝ)) *
        (K * L^(1/10 : ℝ) * L^(-33/20 : ℝ) * (36 * L^(5/2 : ℝ))) :=
      hWeight.trans (mul_le_mul_of_nonneg_left hMain (by positivity))
    _ = A * L^(191/200 : ℝ) := by
      dsimp only [A]
      calc
        _ = (36 * K * Real.sqrt c.mass) *
            (((L^(1/200 : ℝ) * L^(1/10 : ℝ)) * L^(-33/20 : ℝ)) * L^(5/2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]; norm_num
    _ ≤ L^(1/40 : ℝ) * L^(191/200 : ℝ) := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ ≤ L^(1 + (-1/100) : ℝ) := by
      rw [← Real.rpow_add hL₀]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = L*L^(-1/100 : ℝ) := by rw [Real.rpow_add hL₀, Real.rpow_one]

end QG.Scalar.Dynamics.Einstein
