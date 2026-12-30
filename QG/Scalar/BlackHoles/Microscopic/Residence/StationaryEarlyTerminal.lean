import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySelectedDatedExit

/-! Pointwise date and slot estimates from the actual terminal margins. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open private terminalSize_half from QG.Scalar.BlackHoles.Microscopic.Partners.TerminalFit

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : IdleLaw.Setting} {d : Mesh s} {G : StationaryContactData d}
  {A : Allocation d} {E : ExteriorFallbackMargins d}

private theorem Terminal.one_le_cost (T : Terminal B G A E) : 1 ≤ T.K := by
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  linarith only [T.cost, mul_nonneg hA (sq_nonneg d.C)]

/-- Every physical first-arrival certificate already imposes this
pointwise radius bound before any dated decoder is constructed. -/
theorem Terminal.log_radius_ge (T : Terminal B G A E) :
    625 * T.K ≤ Real.log (r s.1) := by
  have hK := T.one_le_cost
  have hpow : T.K ≤ T.K ^ 6 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ hK (show (1 : ℕ) ≤ 6 by decide))
  calc
    625 * T.K ≤ 625 * T.K ^ 6 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (25 * T.K ^ 3) ^ 2 := by ring
    _ ≤ _ := T.retention

private theorem live_mass_bounds {l : Live B} :
    r l.val.1 / 3 ≤ l.val.2.1 ∧ l.val.2.1 ≤ 3 * r l.val.1 := by
  have hR : 0 ≤ r l.val.1 := by unfold r; positivity
  exact ⟨by linarith only [l.property.2.1.1, hR], by linarith only [l.property.2.1.2, hR]⟩

private theorem Terminal.mass_ge_radius {l : Live B} {d : Mesh l.val}
    {G : StationaryContactData d} {A : Allocation d} {E : ExteriorFallbackMargins d}
    (T : Terminal B G A E) : 200 * T.K ≤ l.val.2.1 := by
  have hR : 0 < r l.val.1 := by unfold r; positivity
  linarith only [T.log_radius_ge, Real.log_le_sub_one_of_pos hR, (live_mass_bounds (l := l)).1,
    T.one_le_cost]

/-- The original cubic aperture covers both the rounded first-arrival
cutoff and its logarithmic drain, at this very key. -/
theorem RoundedContact.dated_slots {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    {k : ℕ} {D : StageDesign} (C : RoundedContact B l L k D) :
    C.terminal.cutoff + terminalExtraSlots (r l.val.1) ≤ ⌊r l.val.1 ^ 3⌋₊ + 1 := by
  let R := r l.val.1
  let M := l.val.2.1
  let t := Real.log R
  have ht : 625 ≤ t := by
    linarith only [C.terminal.log_radius_ge, C.terminal.one_le_cost]
  have hRpos : 0 < R := by dsimp [R]; unfold r; positivity
  have hlog := Real.log_le_sub_one_of_pos hRpos
  have hR : 16 ≤ R := by linarith only [hlog, ht]
  have hM : 0 < M := by linarith only [(live_mass_bounds (l := l)).1, hR]
  have hlM₀ : 0 ≤ Real.log M := by linarith only [C.terminal.logMass]
  have hM₂ : M ≤ R ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show 3 ≤ R by linarith) hRpos.le
    nlinarith only [(live_mass_bounds (l := l)).2, h]
  have hlM : Real.log M ≤ 2 * t := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hM hM₂
  have hprod : M ^ 2 * length₂ l.val ≤ 36 * (R ^ 2 * t ^ 2) := calc
    _ ≤ (3 * R) ^ 2 * (2 * t) ^ 2 := by
      exact mul_le_mul (pow_le_pow_left₀ hM.le (live_mass_bounds (l := l)).2 2)
        (pow_le_pow_left₀ hlM₀ hlM 2) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  have hpow : t ^ 4 / 24 ≤ R := by
    have h := Real.pow_div_factorial_le_exp (x := t) (by linarith) 4
    rw [show Nat.factorial 4 = 24 by decide, show Real.exp t = R from Real.exp_log hRpos] at h
    exact h
  have hsmall : 72 * t ^ 2 ≤ R := by
    have ht₂ : 1728 ≤ t ^ 2 := (by norm_num : (1728 : ℝ) ≤ 625 ^ 2).trans
      (pow_le_pow_left₀ (by norm_num) ht 2)
    nlinarith only [hpow, mul_le_mul_of_nonneg_right ht₂ (sq_nonneg t)]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hgrid := StationaryUpperResidence.cutoff_count_le (entry (D.mesh L k) B)
    L.spacingPositive C.ready.entryBand.2
  have hcount : ((C.terminal.cutoff : ℕ) : ℝ) ≤ 1 + R ^ 3 / 2 := calc
    _ ≤ ((entry (D.mesh L k) B + 1 : ℕ) : ℝ) := Nat.cast_le.mpr C.cutoff_le
    _ ≤ 1 + M ^ 2 * length₂ l.val / Real.pi := hgrid
    _ ≤ 1 + M ^ 2 * length₂ l.val := by
      exact add_le_add le_rfl (div_le_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hπ)
    _ ≤ 1 + R ^ 3 / 2 := by
      nlinarith only [hprod, mul_le_mul_of_nonneg_left hsmall (sq_nonneg R)]
  have hextra : (terminalExtraSlots R : ℝ) ≤ 8 * t + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 8 * t by linarith)).le
  have hbig : 16 * R ≤ R ^ 3 / 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hR 2
    have hmul : 256 * R ≤ R ^ 3 := calc
      _ ≤ R ^ 2 * R := mul_le_mul_of_nonneg_right (by norm_num at h ⊢; exact h) hRpos.le
      _ = _ := by ring
    linarith only [hmul, hRpos]
  apply Nat.le_succ_of_le
  apply Nat.le_floor
  push_cast
  linarith only [hcount, hextra, hlog, hbig, hR]

/-- The terminal margin controls the low lines and the rounding width.
For the main lines the one pointwise mesh price `20 K * high ≤ M`
then proves the full strict band gap. -/
theorem Terminal.dated_band_gap {l : Live B} {d : Mesh l.val}
    {G : StationaryContactData d} {A : Allocation d} {E : ExteriorFallbackMargins d}
    (T : Terminal B G A E) (hMain : 20 * T.K * d.high ≤ l.val.2.1) :
    DatedExitBandGap d := by
  let M := l.val.2.1
  let t := Real.log M
  let n := terminalSize d / 2
  have hK := T.one_le_cost
  have hKpos : 0 < T.K := by linarith
  have hM := T.mass_ge_radius
  have hMpos : 0 < M := by linarith
  have ht : 20 * T.K ≤ t := by linarith only [T.compare, T.log_radius_ge, hKpos]
  have ht₁ : 1 ≤ t := T.logMass
  have hdC : 1 < d.C := d.allowed.2.2.2.2.2.2.1
  have hdA : 0 < d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hsqrt : Real.sqrt (length₂ l.val) = t := Real.sqrt_sq (by linarith)
  have hn : n = ⌈d.A * d.C ^ 2 * t / 2⌉₊ := terminalSize_half d
  have hnpos : 0 < (n : ℝ) := by
    rw [hn]
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hsize : (n : ℝ) ≤ T.K * t := by
    rw [hn]
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ d.A * d.C ^ 2 * t / 2 by positivity)).le
    nlinarith only [hceil, ht₁, mul_le_mul_of_nonneg_right T.cost (show 0 ≤ t by linarith)]
  have hline : (0.9 : ℝ) / T.K ≤ (0.9 * d.C * t) / (n : ℝ) := by
    apply (le_div_iff₀ hnpos).mpr
    calc
      _ ≤ (0.9 : ℝ) / T.K * (T.K * t) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = 0.9 * t := by field_simp
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hdC.le (show 0 ≤ t by linarith)]
  have hMain' : d.high / M ≤ 1 / (20 * T.K) := by
    rw [div_le_div_iff₀ hMpos (by positivity : 0 < 20 * T.K)]
    linarith only [hMain]
  have hLow : (1/5 : ℝ) / (d.C * t) ≤ 1 / (20 * T.K) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity : 0 < 20 * T.K)]
    have h := ht.trans (le_mul_of_one_le_left (by linarith : 0 ≤ t) hdC.le)
    linarith only [h, hKpos]
  have hSpace : spacing l.val ≤ 1 / (20 * T.K) := by
    change 2 * Real.pi / (M * t ^ 2) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity : 0 < 20 * T.K)]
    have ht₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht₁ 2
    have hh := le_mul_of_one_le_right hMpos.le (by simpa only [one_pow] using ht₂)
    change 200 * T.K ≤ M at hM
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hKpos.le
    linarith only [hM, hh, hπ, hKpos]
  unfold DatedExitBandGap
  rw [hsqrt, max_lt_iff]
  have hi : 0 < T.K⁻¹ := inv_pos.mpr hKpos
  rw [show (0.9 : ℝ) / T.K = 0.9 * T.K⁻¹ by ring] at hline
  have he : 1 / (20 * T.K) = (1/20 : ℝ) * T.K⁻¹ := by field_simp
  rw [he] at hMain' hLow hSpace
  constructor <;> linarith only [hline, hMain', hLow, hSpace, hi]

/-- In the original stage zero mesh the main-line price is automatic. -/
theorem RoundedContact.dated_band_gap_stage_zero
    {l : Live B} {L : LivePartnerLayout B.clock.s l.val} {D : StageDesign}
    (C : RoundedContact B l L 0 D) : DatedExitBandGap C.inputs.d := by
  apply C.terminal.dated_band_gap
  change 20 * C.terminal.K * (((0 : ℕ) : ℝ) + 2) ≤ l.val.2.1
  rw [Nat.cast_zero]
  linarith only [C.terminal.mass_ge_radius, C.terminal.one_le_cost]

/-- A live key below this radius has no canonical stationary opening
input with the current terminal contract. -/
theorem inputs_empty_of_log_radius_lt (hsmall : Real.log (r s.1) < 625) :
    IsEmpty (Inputs B s) :=
  ⟨fun C => by linarith only [C.terminal.log_radius_ge, C.terminal.one_le_cost, hsmall]⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
