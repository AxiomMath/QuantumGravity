import QG.Scalar.Fields.Newton.Activation.ShortJetProduct

/-! Powers of a centred normalized factor. At each step the incident
graph order decreases by one weight, even if the physical operator
does not preserve that graph. -/

noncomputable section

namespace QG.Scalar.Fields.ShortJets

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {q : ℕ} {S : Sectors H} {c : Constants} {L C : ℝ}
    {f : Amp} {T : Op H} {t : Amp → ℝ}

theorem power (h : ShortJets q S c L f T t C) (m : ℕ) :
    ShortJets q S c L f (T^m) (t^m) ((5*C)^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero,show (1 : Amp → ℝ) = fun _ => 1 from rfl]
    simpa only [one_smul,abs_one] using (const q S c h.1 f 1)
  | succ m ih =>
    rw [pow_succ',pow_succ',pow_succ']
    exact h.mul ih

theorem centred_power (h : ShortJets q S c L f T t C) (ht : t f = 0)
    (m : ℕ) (hm : m ≤ q+1) :
    let J := S.jointEnergy c.hbar 1
    let V := (S.displacement (L • f)).trans (S.scaling L)
    ∀ v : movingEnergyCore J,
      ‖(T^m) (V v.val)‖ ≤ (5*C)^m * shortWeight J L m v := by
  intro J V
  induction m with
  | zero =>
    intro v
    rw [pow_zero,pow_zero,one_mul,shortWeight_zero]
    exact (V.norm_map v.val).le
  | succ m ih =>
    intro v
    have hm' : m ≤ q := Nat.le_of_succ_le_succ hm
    obtain ⟨w,err,b⟩ := (h.2 m hm').step v
    rw [ht,zero_smul,zero_add] at err
    have hC := h.nonneg
    have hP : 0 ≤ (5*C)^m := by positivity
    have hOp := ((h.power m).2 q le_rfl).op
    have h₁ := ((T^m).le_of_opNorm_le hOp (T (V v.val) - V w.val)).trans
      (mul_le_mul_of_nonneg_left err hP)
    have h₂ := (ih (Nat.le_succ_of_le hm') w).trans (mul_le_mul_of_nonneg_left b hP)
    rw [map_sub] at h₁
    rw [pow_succ,pow_succ]
    change ‖(T^m) (T (V v.val))‖ ≤ _
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans ?_)
    linarith only [mul_nonneg hP (mul_nonneg hC (shortWeight_nonneg h.1 (m+1) v))]

/-- All the finitely many Taylor terms can be paid before the
coefficients and the physical scales are fixed. -/
theorem series (h : ShortJets q S c L f T t C) {K : ℝ} {u : ℕ → ℝ}
    (m : ℕ) (hu : ∀ i < m, |u i| ≤ K) :
    ShortJets q S c L f (∑ i ∈ Finset.range m, u i • T^i)
      (∑ i ∈ Finset.range m, u i • t^i) (∑ i ∈ Finset.range m, K * (5*C)^i) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    rw [show (0 : Amp → ℝ) = fun _ => 0 from rfl]
    simpa only [zero_smul,abs_zero] using (const q S c h.1 f 0)
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    have p := h.power m
    exact (ih fun i hi => hu i (Nat.lt_succ_of_lt hi)).add
      ((p.smul (u m)).mono (mul_le_mul_of_nonneg_right (hu m (Nat.lt_succ_self _)) p.nonneg))

end QG.Scalar.Fields.ShortJets
