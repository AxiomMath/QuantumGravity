import QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
import QG.Scalar.Integration.Propagation.RegisteredAdditivePower

/-! The additive and linear Stone columns of the comoving Newton charge
on the common shifted energy domain. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open private movingJointAdditive from QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice
open private additive_stone_budget from QG.Scalar.Integration.Propagation.RegisteredAdditivePower
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem quadratic_additive_energy_graph {H : Hilbert} {h : ℝ} (S : Sectors H)
    (hh : 0 < h) {w : Space3 → ℝ} (hw : Measurable w) {κ : ℝ} (hκ : 0 ≤ κ)
    (hW : ∀ k, |w k| ≤ κ * (h * ‖k‖)^2) (m : ℕ) {v z : H.E}
    (hz : Graph ((S.fock h).energy.power ((m : ℝ)+2)) v z) :
    ∃ y, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y ∧
      (S.fock h).energy.graphBound m y (κ * ‖z‖) := by
  let E := (S.fock h).energy
  let hE := (S.energyScale hh).nonnegative
  let W := movingJointAdditive h w hw
  let b (p : ℝ × ℝ) : ℝ := max (-κ) (min κ (p.2 / (1 + p.1)^2))
  let B (p : ℝ × ℝ) : ℂ := b p
  have hb (p : ℝ × ℝ) : |b p| ≤ κ :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hNorm (p : ℝ × ℝ) : ‖B p‖ ≤ κ := (Complex.norm_real (b p)).trans_le (hb p)
  have hB : IsBoundedBorel B :=
    ⟨(show Measurable b by unfold b; fun_prop).complex_ofReal, κ, hNorm⟩
  have hRatio {n : ℕ} (k : Shell n) :
      b (W.value n k) * (1 + (freeTotal h k).1)^2 = ∑ i, w (k i) := by
    let a (i : Fin n) := h * ‖k i‖
    let e := ∑ i, a i
    let s := ∑ i, w (k i)
    have ha (i : Fin n) : 0 ≤ a i := mul_nonneg hh.le (norm_nonneg _)
    have he : 0 ≤ e := Finset.sum_nonneg fun i _ => ha i
    have hDen : 0 < (1 + e)^2 := by positivity
    have hup : |s| ≤ κ * (1 + e)^2 := calc
      _ ≤ ∑ i, |w (k i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, κ * a i ^ 2 := Finset.sum_le_sum fun i _ => hW (k i)
      _ = κ * ∑ i, a i ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ κ * e^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => ha i) hκ
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (by linarith) 2) hκ
    have hs : |s / (1 + e)^2| ≤ κ := by
      rw [abs_div, abs_of_pos hDen]
      exact (div_le_iff₀ hDen).mpr hup
    change max (-κ) (min κ (s / (1 + (freeTotal h k).1)^2)) *
      (1 + (freeTotal h k).1)^2 = s
    rw [show (freeTotal h k).1 = e from freeTotal_time k,
      min_eq_right (abs_le.mp hs).2, max_eq_right (abs_le.mp hs).1]
    exact div_mul_cancel₀ _ hDen.ne'
  let T := (W.spectral S).bounded B
  obtain ⟨z₂, hz₂, _⟩ := powerMono hE
    (show (2 : ℝ) ≤ (m : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) m]) hz
  have hzz : Graph (E.power m) z₂ z :=
    (powerProduct hE hz₂ m z).mpr (by simpa only [add_comm] using hz)
  refine ⟨T z₂, ?_, T z, ?_,
    (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right (boundedNorm _ hB hκ hNorm) (norm_nonneg _))⟩
  · change Graph (((sharpAdditiveObservable w hw).spectral S).mult freq) v (T z₂)
    apply ((sharpAdditiveObservable w hw).spectral_graph S freqMeas v (T z₂)).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₂, (S.energy_graph (powerMeas 2) v z₂).mp hz₂ n]
      with k hT hzK
    rw [show S.wave n (T z₂) k = _ from hT, hzK, smul_smul]
    congr 1
    change B (W.value n k) * powerSymbol 2 (freeTotal h k).1 = ((∑ i, w (k i) : ℝ) : ℂ)
    rw [powerSymbol, Real.rpow_two]
    change (b (W.value n k) : ℂ) * (((1 + (freeTotal h k).1)^2 : ℝ) : ℂ) = ↑(∑ i, w (k i))
    rw [← Complex.ofReal_mul, hRatio]
  · apply (S.energy_graph (powerMeas m) _ _).mpr
    intro n
    filter_upwards [W.spectral_bounded S hB n z₂, W.spectral_bounded S hB n z,
      (S.energy_graph (powerMeas m) z₂ z).mp hzz n] with k hT₂ hTz hzK
    rw [show S.wave n (T z) k = _ from hTz, show S.wave n (T z₂) k = _ from hT₂, hzK, smul_comm]

private theorem newton_charge_weight_abs_le_square (c : Constants) (L B t : ℝ) (k : Space3) :
    |newtonChargeWeight c L B t k| ≤ frequency c k ^ 2 := by
  have h : 0 ≤ newtonChargeWeight c L B t k := by
    unfold newtonChargeWeight
    split
    · exact le_min (sq_nonneg _) (sq_nonneg _)
    · exact le_rfl
  rw [abs_of_nonneg h]
  exact newtonChargeWeight_le_square c L B t k

/-- Both charge columns act on the same smooth energy domain. The constants
are uniform in the scale, both charge cutoffs and the incident amplitude. -/
theorem newton_charge_columns {H : Hilbert} (S : Sectors H) (c : Constants) (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ B t : ℝ, ∀ {f : Amp},
      Amplitude f → (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      let E := (S.fock c.hbar).energy
      ∃ (A : Module.End ℂ (movingEnergyCore E)) (X : Spectrum H)
          (R : Module.End ℂ (movingEnergyCore E)),
        Stone X (fun s => S.displacement (s • (Complex.I • weightAmp (newtonChargeWeight c L B t) f))) ∧
        (∀ v, Graph (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) v.1 (A v).1) ∧
        (∀ v, Graph X.operator v.1 (R v).1) ∧
        ∀ m ≤ n, movingCoreBound A m (m+2) C ∧
          movingCoreBound R m (m+2) (C * normAmp (weightAmp (labelWeight (n+3)) f)) := by
  let κ := (c.length / c.hbar)^2
  let κ₁ := c.length^2 / c.hbar
  have hκ : 0 ≤ κ := sq_nonneg _
  have hκ₁ : 0 ≤ κ₁ := div_nonneg (sq_nonneg _) c.quantum.le
  obtain ⟨C, hC, hStone⟩ := additive_stone_budget (c := c) S hκ₁ (n+1)
  refine ⟨max 1 (max κ C), le_max_left _ _, ?_⟩
  intro L _hL B t f hf hfW E
  let w := newtonChargeWeight c L B t
  let hw := newtonChargeWeight_measurable c L B t
  have hAdd (k : Space3) : |w k| ≤ κ * (c.hbar * ‖k‖)^2 :=
    (newton_charge_weight_abs_le_square c L B t k).trans_eq (by
      dsimp only [κ, frequency]
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ c.quantum.ne'])
  obtain ⟨A, hA, hACost⟩ := movingCore_lift (E := E)
    (Spectrum.operator ((newtonChargeComoving c L B t).spectral S)) 2 (fun _ => κ)
    (fun m v => quadratic_additive_energy_graph S c.quantum hw hκ hAdd m
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using movingCorePower_graph E (m+2) v))
  let p (k : Space3) := 1 + ‖k‖
  let f' := weightAmp p f
  let w' (k : Space3) := w k / p k
  have hp (k : Space3) : 0 < p k := by dsimp [p]; positivity
  have hpMeas : Measurable p := measurable_const.add measurable_norm
  have hf' : Amplitude f' := (weightAmp_budget hf hpMeas (hfW 1) zero_le_one fun k => by
    rw [abs_of_pos (hp k), abs_of_nonneg (labelWeight_nonneg 1 k), one_mul]
    change p k ≤ p k ^ 1 * (1 + ‖k‖ ^ (-3 / 4 : ℝ))
    rw [pow_one]
    exact le_mul_of_one_le_right (hp k).le
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))).1
  have hWeighted (j : ℕ) : weightAmp (labelWeight j) f' = weightAmp (labelWeight (j+1)) f := by
    funext k i
    have hLabel : labelWeight j k * p k = labelWeight (j+1) k := by
      simp only [labelWeight, p, pow_succ]
      ring
    simp only [f', weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hLabel]
  have hLin (k : Space3) : |w' k| ≤ κ₁ * (c.hbar * ‖k‖) := by
    change |w k / p k| ≤ _
    rw [abs_div, abs_of_pos (hp k), div_le_iff₀ (hp k)]
    calc
      _ ≤ frequency c k ^ 2 := newton_charge_weight_abs_le_square c L B t k
      _ = c.length^2 * ‖k‖^2 := by rw [frequency, mul_pow]
      _ ≤ c.length^2 * (‖k‖ * p k) := by
        rw [pow_two ‖k‖]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
          (sq_nonneg _)
      _ = _ := by dsimp only [κ₁]; field_simp [c.quantum.ne']
  obtain ⟨X, R, hX, hR, hRCost⟩ := hStone (w := w') (hw.div hpMeas) hLin hf'
    fun j => hWeighted j ▸ hfW (j+1)
  have hWeight : weightAmp w' f' = weightAmp w f := by
    funext k i
    simp only [w', f', weightAmp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
    rw [div_mul_cancel₀ _ (hp k).ne']
  rw [hWeight] at hX
  refine ⟨A, X, R, hX, hA, hR, fun m hm =>
    ⟨movingCoreBound_mono ((le_max_left _ _).trans (le_max_right _ _)) (hACost m), ?_⟩⟩
  have hCost := hRCost m (Nat.lt_succ_of_le hm)
  rw [hWeighted] at hCost
  have hN : 0 ≤ normAmp (weightAmp (labelWeight (n+3)) f) := Real.sqrt_nonneg _
  exact movingCoreBound_mono
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hN)
    (movingCoreBound_mono_input (S.energyScale c.quantum).nonnegative
      (by omega) (mul_nonneg hC hN) hCost)

end QG.Scalar.Fields
