import QG.Scalar.Fields.Newton.Profiles.NewtonFittedWeight
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! The actual scaled velocity built from the free term and the
at most five first variations of the signed trial. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private ordinary_linearLabel_budget center_budget weightAmp_budget labelWeight_nonneg
  labelWeight_mono from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The velocity includes the dilation L of the displacement, with
the same sign on both sides of time zero. -/
def newtonSignedVelocity (c : Constants) (f : Amp) (L : ℝ) (I : Finset ℕ) (P : ℕ → Amp) : Amp :=
  (-(L/c.hbar)) • (QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f + ∑ i ∈ I, P i)

private theorem velocity_sum {P : ℕ → Amp} {I : Finset ℕ} {R : ℝ}
    (h : ∀ i ∈ I, Amplitude (P i) ∧ Amplitude (weightAmp (labelWeight 17) (P i)) ∧
      normAmp (weightAmp (labelWeight 17) (P i)) ≤ R) :
    Amplitude (∑ i ∈ I, P i) ∧ Amplitude (weightAmp (labelWeight 17) (∑ i ∈ I, P i)) ∧
      normAmp (weightAmp (labelWeight 17) (∑ i ∈ I, P i)) ≤ I.card * R := by
  induction I using Finset.induction_on with
  | empty =>
    have h0 : weightAmp (labelWeight 17) 0 = 0 := by funext k; exact smul_zero _
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, h0, normAmp_zero]
    exact ⟨zero_amplitude,zero_amplitude,le_rfl⟩
  | @insert i I hi ih =>
    obtain ⟨ha,hw,hN⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨ha',hw',hN'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,weighted_amp_add,Finset.card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one]
    exact ⟨amplitude_add ha ha',amplitude_add hw hw',
      (normAmp_add_bound hw hw').trans ((add_le_add hN hN').trans_eq (by ring))⟩

/-- Lower the label weight on the same representative. -/
theorem newton_lower_label {m n : ℕ} (h : m ≤ n) {f : Amp}
    (hf : Amplitude f) (hw : Amplitude (weightAmp (labelWeight n) f)) :
    Amplitude (weightAmp (labelWeight m) f) ∧
      normAmp (weightAmp (labelWeight m) f) ≤ normAmp (weightAmp (labelWeight n) f) := by
  have hB := weightAmp_budget hf (LabelBounds.measurable_labelWeight m) hw zero_le_one
    (fun k => by
      rw [one_mul,abs_of_nonneg (labelWeight_nonneg _ _),abs_of_nonneg (labelWeight_nonneg _ _)]
      exact labelWeight_mono h k)
  rwa [one_mul] at hB

/-- Each first variation may cost up to √L in the seventeenth
label norm. This pays the full velocity including its free term. -/
theorem newton_signed_velocity (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 18) f) →
      normAmp (weightAmp (labelWeight 18) f) ≤ L^(1/4:ℝ) →
      ∀ {I : Finset ℕ} {P : ℕ → Amp}, I.card ≤ 5 →
      (∀ i ∈ I, Amplitude (P i) ∧ Amplitude (weightAmp (labelWeight 17) (P i)) ∧
        normAmp (weightAmp (labelWeight 17) (P i)) ≤ L^(1/2:ℝ)) →
      let g := newtonSignedVelocity c f L I P
      Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
        Amplitude (weightAmp (labelWeight 17) g) ∧ normAmp (weightAmp (labelWeight 17) g) ≤ L^2 := by
  have hℏ := c.quantum
  have large := (tendsto_rpow_atTop (by norm_num : 0 < (1/2:ℝ))).eventually_ge_atTop
    ((c.hbar+5)/c.hbar)
  filter_upwards [large,eventually_ge_atTop (1:ℝ)] with L hLarge hOne f hf hw hN I P hi hP g
  have hL := zero_lt_one.trans_le hOne
  let z := QG.Scalar.Integration.ordinaryFreeEnergyLinearLabel c.hbar f
  have hz : Amplitude z :=
    amplitude_smul _ (center_budget hℏ.le hf (by decide : 0 < (18:ℕ)) hw).1
  obtain ⟨hzW,hzN⟩ := ordinary_linearLabel_budget hℏ.le hf (by decide : 17 + 1 ≤ 18) hw
  obtain ⟨ha,haW,haN⟩ := velocity_sum hP
  have hg : Amplitude g := line_valid (amplitude_add hz ha) _
  have hgW : Amplitude (weightAmp (labelWeight 17) g) := by
    unfold g newtonSignedVelocity
    rw [weightAmp_real_smul,weighted_amp_add]
    exact line_valid (amplitude_add hzW haW) _
  refine ⟨hg,(newton_lower_label (by decide : 1 ≤ 17) hg hgW).1,hgW,?_⟩
  let Z := weightAmp (labelWeight 17) z + weightAmp (labelWeight 17) (∑ i ∈ I, P i)
  have hZ : normAmp Z ≤ (c.hbar+5)*L^(1/2:ℝ) := by
    rw [add_mul]
    refine (normAmp_add_bound hzW haW).trans (add_le_add (hzN.trans ?_) (haN.trans ?_))
    · exact mul_le_mul_of_nonneg_left (hN.trans
        (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num))) hℏ.le
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Real.rpow_nonneg hL.le _)
  rw [← ampLp_norm hgW]
  unfold g newtonSignedVelocity
  rw [weightAmp_real_smul, weighted_amp_add]
  change ‖ampLp (((-(L/c.hbar) : ℝ) : ℂ) • Z)‖ ≤ _
  rw [ampLp_smul _ (amplitude_add hzW haW),norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_neg,abs_of_pos (div_pos hL hℏ), ampLp_norm (amplitude_add hzW haW)]
  calc
    _ ≤ L/c.hbar * ((c.hbar+5)*L^(1/2:ℝ)) := mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = L * (((c.hbar+5)/c.hbar)*L^(1/2:ℝ)) := by ring
    _ ≤ L * (L^(1/2:ℝ)*L^(1/2:ℝ)) := by gcongr
    _ = L^2 := by rw [← Real.rpow_add hL]; norm_num [pow_two]

end QG.Scalar.Laboratory
