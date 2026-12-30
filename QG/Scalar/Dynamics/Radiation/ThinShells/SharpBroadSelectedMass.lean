import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitMenu

/-! The large comoving frequency norm gives quantitative mass in the selected Newton hit band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newtonHitBand)
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

private def selectedMiddle (l : ℝ) : Set Space3 :=
  (fun k : Space3 => ‖k‖) ⁻¹' Icc (l^(-1/50:ℝ)) (l^(1/50:ℝ))

private theorem selected_band_geometry (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ j : ℕ, l^(99/100:ℝ)/8 ≤ c.mass*r j → c.mass*r j ≤ 8*l →
      selectedMiddle l ⊆ (fun k : Space3 => l⁻¹ • k) ⁻¹' newtonHitBand c j := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/100)).eventually_ge_atTop (8*c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop (8/c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually_ge_atTop
      (max c.length c.length⁻¹)] with l hl hScale₀ hScale₁ hLength
  intro j hj₀ hj₁ k hk
  have hp := zero_lt_one.trans_le hl
  have hr : 0 < r j := by unfold r; positivity
  have hr₀ : l^(9/10:ℝ) ≤ r j := by
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      _ = ((8*c.mass)*l^(9/10:ℝ))/8 := by ring
      _ ≤ (l^(9/100:ℝ)*l^(9/10:ℝ))/8 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hScale₀ (by positivity)) (by norm_num)
      _ = l^(99/100:ℝ)/8 := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ _ := hj₀
  have hr₁ : r j ≤ l^(11/10:ℝ) := by
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      _ ≤ 8*l := hj₁
      _ ≤ (l^(1/10:ℝ)*c.mass)*l := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hScale₁) hp.le
      _ = _ := by
        rw [show l^(1/10:ℝ)*c.mass*l = c.mass*(l^(1/10:ℝ)*l) by ring]
        nth_rw 2 [← Real.rpow_one l]
        rw [← Real.rpow_add hp]
        norm_num
  have hc₀ : l^(-1/20:ℝ) ≤ c.length := by
    rw [show (-1/20:ℝ) = -(1/20:ℝ) by norm_num, Real.rpow_neg hp.le]
    exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hp _)).2
      ((inv_le_iff_one_le_mul₀ hc).1 ((le_max_right ..).trans hLength) |>.trans_eq (mul_comm ..))
  have hc₁ : c.length ≤ l^(1/20:ℝ) := (le_max_left ..).trans hLength
  have hk' : ‖k‖ ∈ Icc (l^(-1/50:ℝ)) (l^(1/50:ℝ)) := hk
  have he : frequency c (l⁻¹ • k) = c.length*(l^(-(1:ℝ))*‖k‖) := by
    rw [frequency, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), Real.rpow_neg_one]
  change frequency c (l⁻¹ • k) ∈ Icc ((r j)^(-(5/4):ℝ)) ((r j)^(-(3/4):ℝ))
  rw [he]
  constructor
  · calc
      _ ≤ (l^(9/10:ℝ))^(-(5/4):ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) hr₀ (by norm_num)
      _ = l^(-9/8:ℝ) := by rw [← Real.rpow_mul hp.le]; norm_num
      _ ≤ l^(-107/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = l^(-1/20:ℝ)*(l^(-(1:ℝ))*l^(-1/50:ℝ)) := by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp]
        norm_num
      _ ≤ _ := mul_le_mul hc₀ (mul_le_mul_of_nonneg_left hk'.1 (by positivity)) (by positivity) hc.le
  · calc
      _ ≤ l^(1/20:ℝ)*(l^(-(1:ℝ))*l^(1/50:ℝ)) :=
        mul_le_mul hc₁ (mul_le_mul_of_nonneg_left hk'.2 (by positivity)) (by positivity) (by positivity)
      _ = l^(-93/100:ℝ) := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
      _ ≤ l^(-33/40:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
      _ = (l^(11/10:ℝ))^(-(3/4):ℝ) := by rw [← Real.rpow_mul hp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hr hr₁ (by norm_num)

private theorem selected_middle_mass {l : ℝ} (hl : 1 ≤ l) {f : Amp}
    (hf : Amplitude f) (hfw : Amplitude (weightAmp (fun k => ‖k‖) f))
    (hW : Amplitude (weightAmp (labelWeight 3) f))
    (hSize : normAmp (weightAmp (labelWeight 3) f) ≤ l^(1/100:ℝ))
    (hFrequency : 2*l^(-1/100:ℝ) ≤ normAmp (weightAmp (fun k => ‖k‖) f)) :
    l^(-1/16:ℝ) ≤ normAmp ((selectedMiddle l).indicator f) := by
  classical
  let A := selectedMiddle l
  let g := weightAmp (fun k => ‖k‖) f
  have hg : Amplitude g := hfw
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_norm
  have hp := zero_lt_one.trans_le hl
  have hInside : normAmp (A.indicator g) ≤ l^(1/50:ℝ)*normAmp (A.indicator f) := by
    have ha := amplitude_indicator hf hA
    have he : normAmp (((l^(1/50:ℝ) : ℝ) : ℂ) • A.indicator f) =
        l^(1/50:ℝ)*normAmp (A.indicator f) :=
      (normAmp_real_smul (l^(1/50:ℝ)) ha).trans
        (by rw [abs_of_nonneg (Real.rpow_nonneg hp.le _)])
    rw [← he]
    refine normAmp_le_of_component_le (amplitude_indicator hg hA)
      (amplitude_smul ((l^(1/50:ℝ) : ℝ) : ℂ) ha) ?_
    intro k i
    by_cases hk : k ∈ A
    · have hk' : ‖k‖ ∈ Icc (l^(-1/50:ℝ)) (l^(1/50:ℝ)) := hk
      simp only [Pi.smul_apply, indicator_of_mem hk, g, weightAmp, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k), abs_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact mul_le_mul_of_nonneg_right hk'.2 (norm_nonneg _)
    · simp only [indicator_of_notMem hk, Pi.zero_apply, norm_zero]
      positivity
  have hOutside : normAmp (Aᶜ.indicator g) ≤ l^(-1/50:ℝ)*normAmp (weightAmp (labelWeight 3) f) := by
    have he : normAmp (((l^(-1/50:ℝ) : ℝ) : ℂ) • weightAmp (labelWeight 3) f) =
        l^(-1/50:ℝ)*normAmp (weightAmp (labelWeight 3) f) :=
      (normAmp_real_smul (l^(-1/50:ℝ)) hW).trans
        (by rw [abs_of_nonneg (Real.rpow_nonneg hp.le _)])
    rw [← he]
    refine normAmp_le_of_component_le (amplitude_indicator hg hA.compl)
      (amplitude_smul ((l^(-1/50:ℝ) : ℝ) : ℂ) hW) ?_
    intro k i
    by_cases hk : k ∈ Aᶜ
    · have hBound : ‖k‖ ≤ l^(-1/50:ℝ)*labelWeight 3 k := by
        change ¬ ‖k‖ ∈ Icc (l^(-1/50:ℝ)) (l^(1/50:ℝ)) at hk
        simp only [mem_Icc, not_and_or, not_le] at hk
        rcases hk with hLow | hHigh
        · exact hLow.le.trans (le_mul_of_one_le_right (by positivity) (labelWeight_ge_one 3 k))
        · have hv : l^(1/50:ℝ)*‖k‖ ≤ labelWeight 3 k := calc
            _ ≤ ‖k‖*‖k‖ := mul_le_mul_of_nonneg_right hHigh.le (norm_nonneg _)
            _ ≤ (1+‖k‖)^3 := by
              have ht := norm_nonneg k
              calc
                ‖k‖*‖k‖ = ‖k‖^(2:ℕ) := by ring
                _ ≤ (1+‖k‖)^(2:ℕ) := pow_le_pow_left₀ ht (by linarith) 2
                _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
            _ ≤ _ := by
              unfold labelWeight
              exact le_mul_of_one_le_right (by positivity)
                (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))
          calc
            ‖k‖ = l^(-1/50:ℝ)*(l^(1/50:ℝ)*‖k‖) := by
              rw [← mul_assoc, ← Real.rpow_add hp]
              norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
      simp only [indicator_of_mem hk, g, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg k), abs_of_nonneg (Real.rpow_nonneg hp.le _),
        abs_of_nonneg (show 0 ≤ labelWeight 3 k by unfold labelWeight; positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
    · simp only [indicator_of_notMem hk, Pi.zero_apply, norm_zero]
      positivity
  have hTail : normAmp (Aᶜ.indicator g) ≤ l^(-1/100:ℝ) := calc
    _ ≤ l^(-1/50:ℝ)*normAmp (weightAmp (labelWeight 3) f) := hOutside
    _ ≤ l^(-1/50:ℝ)*l^(1/100:ℝ) := mul_le_mul_of_nonneg_left hSize (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have hG : A.indicator g + Aᶜ.indicator g = g := by
    funext k
    by_cases hk : k ∈ A <;> simp [hk]
  have hBoth := (normAmp_add_bound (amplitude_indicator hg hA) (amplitude_indicator hg hA.compl)).trans
    (add_le_add hInside hTail)
  rw [hG] at hBoth
  have hIn : l^(-1/100:ℝ) ≤ l^(1/50:ℝ)*normAmp (A.indicator f) := by
    change 2*l^(-1/100:ℝ) ≤ normAmp g at hFrequency
    linarith only [hFrequency, hBoth]
  calc
    _ ≤ l^(-3/100:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (1/50))
      rw [← Real.rpow_add hp, show (1/50:ℝ)+(-3/100) = -1/100 by norm_num]
      exact hIn

/-- A large broad entry retains power-sized amplitude in the selected physical Newton hit band. -/
theorem BroadFrequencyLarge.selected_mass {c : Constants} {W : Windows} {L b : ℕ → ℝ}
    {x : ℕ → Amp} (h : BroadFrequencyLarge W L x) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x) :
    ∀ᶠ n in atTop, ∀ j, L n^(99/100:ℝ)/8 ≤ c.mass*r j → c.mass*r j ≤ 8*L n →
      L n^(-1/16:ℝ) ≤ normAmp ((newtonHitBand c j).indicator (dilate (L n) (x n))) := by
  classical
  obtain ⟨M, hM, hSize⟩ := hx.input.size 3
  have hbAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  have hPow : Tendsto (fun n => L n^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually (selected_band_geometry c),
    opening_radius_slow W zero_lt_one hL (1/100) (by norm_num),
    (W.unbounded.comp hPow).eventually_gt_atTop 0, h 4 (by norm_num), hSize,
    hbAbs.eventually_lt_const zero_lt_one,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hL).eventually_ge_atTop M]
    with n hn hGeom hSlow hStage hLarge hSize hb₁ hAbsorb
  intro j hj₀ hj₁
  let l := L n
  let t : ℝ := W.stage (L n^5)
  let U := newtonHitBand c j
  let V := (fun k : Space3 => l⁻¹ • k) ⁻¹' U
  let f := x n
  have hl : 1 ≤ l := hn
  have hp := zero_lt_one.trans_le hl
  have ht : 0 < t := by
    change 0 < W.stage (L n^5) at hStage
    change 0 < (W.stage (L n^5) : ℝ)
    exact_mod_cast hStage
  have htBound : t ≤ l^(1/50:ℝ) := by
    have hRadius := opening_radius_pos W zero_lt_one l
    rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
    calc
      t ≤ 1+t := le_add_of_nonneg_left zero_le_one
      _ = ((openingRadius W 1 l)⁻¹)^2 := by
        change 1+t = ((1 / Real.sqrt (1+t))⁻¹)^2
        rw [one_div, inv_inv, Real.sq_sqrt (by positivity)]
      _ ≤ (l^(1/100:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
      _ = _ := by rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hFrequency : 2*l^(-1/100:ℝ) ≤ normAmp (weightAmp (fun k => ‖k‖) f) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _)
    calc
      _ = 4*l^(-1/50:ℝ) := by rw [mul_pow, ← Real.rpow_mul_natCast hp.le]; norm_num
      _ ≤ 4*l^(-23/1600:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)) (by norm_num)
      _ = 4*(l^(1/50:ℝ))^(-(23/32):ℝ) := by rw [← Real.rpow_mul hp.le]; norm_num
      _ ≤ 4*t^(-(23/32):ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht htBound (by norm_num)) (by norm_num)
      _ ≤ _ := hLarge.le
  have hf := hx.input.valid n
  have hMiddle := selected_middle_mass hl hf (broad_frequency_valid hf (hx.input.weighted n 1)).1
    (hx.input.weighted n 3) (hSize.trans ((mul_le_of_le_one_right hM hb₁.le).trans hAbsorb)) hFrequency
  have hV : MeasurableSet V := by
    have hU : MeasurableSet U := measurableSet_Icc.preimage (by unfold frequency; fun_prop)
    exact hU.preimage (by fun_prop)
  have hA : MeasurableSet (selectedMiddle l) := measurableSet_Icc.preimage measurable_norm
  have hSub : selectedMiddle l ⊆ V := hGeom j hj₀ hj₁
  have hNorm : normAmp ((selectedMiddle l).indicator f) ≤ normAmp (V.indicator f) := by
    apply normAmp_le_of_component_le (amplitude_indicator hf hA) (amplitude_indicator hf hV)
    intro k i
    by_cases hk : k ∈ selectedMiddle l
    · rw [indicator_of_mem hk, indicator_of_mem (hSub hk)]
    · rw [indicator_of_notMem hk, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  have hMem (k : Space3) : l • k ∈ V ↔ k ∈ U := by
    change l⁻¹ • (l • k) ∈ U ↔ k ∈ U
    rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hDilation : U.indicator (dilate l f) = dilate l (V.indicator f) := by
    funext k i
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk, dilate, dilate, indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk, dilate, indicator_of_notMem (mt (hMem k).mp hk)]
      simp
  change l^(-1/16:ℝ) ≤ normAmp (U.indicator (dilate l f))
  rw [hDilation, normAmp, dilate_pair hp, ← normAmp]
  exact hMiddle.trans hNorm

end QG.Scalar.Dynamics.Radiation
