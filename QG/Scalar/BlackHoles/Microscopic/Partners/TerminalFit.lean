import QG.Scalar.BlackHoles.Microscopic.Partners.TerminalCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The terminal words fit every canonical body axis uniformly at large
mass when the fixed mesh constants remain bounded. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology

namespace QG.Scalar.Microscopic

private def terminalExponent : ℝ := 1 - 1 / (8 * Real.pi + 2)

private theorem terminalExponent_pos : 0 < terminalExponent := by
  unfold terminalExponent
  have hp := Real.pi_pos
  have hb : 0 < 8 * Real.pi + 2 := by positivity
  have hl : 1 / (8 * Real.pi + 2) < 1 := (div_lt_iff₀ hb).mpr (by linarith)
  linarith

private theorem terminalExponent_lt_one : terminalExponent < 1 := by
  unfold terminalExponent
  exact sub_lt_self _ (by positivity)

private theorem terminalSize_half {s : IdleLaw.Setting} (d : Mesh s) :
    terminalSize d / 2 = ⌈d.A * d.C ^ 2 * Real.log s.2.1 / 2⌉₊ := by
  simp [terminalSize]

private theorem terminalFit_of_debit {s : IdleLaw.Setting} (d : Mesh s) (m : ℕ)
    (hb : boundary d m) (ht : 1 ≤ Real.log s.2.1)
    (hm : 80 * ((terminalSize d / 2 : ℕ) : ℝ) ^ 2 *
      (1 + Real.exp (terminalExponent * Real.log s.2.1)) ≤ m) :
    0 < terminalSize d / 2 ∧ 60 ≤ m / (terminalSize d / 2) ∧
      (dimension d m : ℝ) ≤
        (((m / (terminalSize d / 2)) / 40 + 1 - terminalSize d / 2 : ℕ) : ℝ) ^
          (terminalSize d / 2) / ((terminalSize d / 2).factorial : ℝ) := by
  let t := Real.log s.2.1
  let n := terminalSize d / 2
  let e := Real.exp (terminalExponent * t)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hA := d.allowed.2.2.2.2.2.2.2.1
  have hC : 0 < d.C := zero_lt_one.trans d.allowed.2.2.2.2.2.2.1
  have hA₀ : 0 < d.A := by linarith [Real.pi_pos]
  have hn : d.A * d.C ^ 2 * t / 2 ≤ (n : ℝ) := by
    dsimp only [n, t]
    rw [terminalSize_half]
    exact Nat.le_ceil _
  have hn₀ : 0 < (n : ℝ) := (by positivity : 0 < d.A * d.C ^ 2 * t / 2).trans_le hn
  have hnN : 0 < n := Nat.cast_pos.mp hn₀
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hnN
  have he : 0 < e := Real.exp_pos _
  have h60 : (60 : ℝ) * n ≤ m := by
    calc
      (60 : ℝ) * n ≤ 80 * (n : ℝ) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) hn₀.le]
      _ ≤ 80 * (n : ℝ) ^ 2 * (1 + e) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ m := hm
  refine ⟨hnN, (Nat.le_div_iff_mul_le hnN).mpr (by exact_mod_cast h60), ?_⟩
  let k := m / n / 40
  have hd : (m : ℝ) < (n : ℝ) * 40 * ((k : ℝ) + 1) := by
    have hdN := Nat.lt_mul_div_succ m (show 0 < n * 40 by positivity)
    rw [← Nat.div_div_eq_div_mul] at hdN
    exact_mod_cast hdN
  have hsteps : (n : ℝ) * (1 + e) ≤ (k : ℝ) + 1 := by
    apply (le_of_mul_le_mul_left _ (show 0 < (n : ℝ) * 40 by positivity))
    calc
      (n : ℝ) * 40 * ((n : ℝ) * (1 + e)) ≤ 80 * (n : ℝ) ^ 2 * (1 + e) := by
        nlinarith [sq_nonneg (n : ℝ), mul_nonneg (sq_nonneg (n : ℝ)) he.le]
      _ ≤ (m : ℝ) := hm
      _ ≤ (n : ℝ) * 40 * ((k : ℝ) + 1) := hd.le
  have hnk : n ≤ k + 1 := by
    exact_mod_cast (show (n : ℝ) ≤ (k : ℝ) + 1 by nlinarith [mul_nonneg hn₀.le he.le])
  have hbase : (n : ℝ) * e ≤ ((k + 1 - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnk, Nat.cast_add, Nat.cast_one]
    linarith only [hsteps]
  have hmass : IdleLaw.mass s m ≤ d.C * t := by
    have hh := hb.2
    simpa [length₂, Real.sqrt_sq ht₀.le, t] using hh
  have hmass₀ : 0 ≤ IdleLaw.mass s m := by
    have hh := hb.1
    exact (mul_nonneg (mul_nonneg (by norm_num) hC.le) (Real.sqrt_nonneg _)).trans hh
  have hdexp : d.rate * IdleLaw.mass s m ^ 2 ≤ (n : ℝ) * (terminalExponent * t) := by
    have hr := d.allowed.2.2.2.2.1
    have hexp : 4 * Real.pi ≤ terminalExponent * (d.A / 2) := by
      have heq : terminalExponent * ((8 * Real.pi + 2) / 2) = 4 * Real.pi + 1 / 2 := by
        unfold terminalExponent
        have hz : 8 * Real.pi + 2 ≠ 0 := by positivity
        field_simp; ring
      calc
        4 * Real.pi ≤ terminalExponent * ((8 * Real.pi + 2) / 2) := by rw [heq]; linarith
        _ ≤ terminalExponent * (d.A / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA.le (by norm_num)) terminalExponent_pos.le
    calc
      d.rate * IdleLaw.mass s m ^ 2 ≤ (4 * Real.pi) * (d.C * t) ^ 2 := by
        exact mul_le_mul hr.2.le (pow_le_pow_left₀ hmass₀ hmass _) (sq_nonneg _) (by positivity)
      _ ≤ (terminalExponent * (d.A / 2)) * (d.C * t) ^ 2 := by gcongr
      _ = (d.A * d.C ^ 2 * t / 2) * (terminalExponent * t) := by ring
      _ ≤ (n : ℝ) * (terminalExponent * t) :=
        mul_le_mul_of_nonneg_right hn (mul_nonneg terminalExponent_pos.le ht₀.le)
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  change (dimension d m : ℝ) ≤ ((k + 1 - n : ℕ) : ℝ) ^ n / (n.factorial : ℝ)
  calc
    (dimension d m : ℝ) ≤ Real.exp (d.rate * IdleLaw.mass s m ^ 2) := Nat.floor_le (by positivity)
    _ ≤ e ^ n := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hdexp
    _ = ((n : ℝ) * e) ^ n / (n : ℝ) ^ n := by
      rw [mul_pow, mul_comm ((n : ℝ) ^ n), mul_div_cancel_right₀ _ (pow_ne_zero _ hn₀.ne')]
    _ ≤ ((k + 1 - n : ℕ) : ℝ) ^ n / (n : ℝ) ^ n := by gcongr
    _ ≤ ((k + 1 - n : ℕ) : ℝ) ^ n / (n.factorial : ℝ) := by
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos n) hfac

/-- At large total mass the terminal fit holds simultaneously for every
boundary level, with the threshold depending only on upper bounds for the
two fixed mesh constants. -/
theorem terminalFit_largeMass (Amax Cmax : ℝ) (hAmax : 0 ≤ Amax) :
    ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      d.A ≤ Amax → d.C ≤ Cmax → ∀ m, boundary d m →
        0 < terminalSize d / 2 ∧ 60 ≤ m / (terminalSize d / 2) ∧
          (dimension d m : ℝ) ≤
            (((m / (terminalSize d / 2)) / 40 + 1 - terminalSize d / 2 : ℕ) : ℝ) ^
              (terminalSize d / 2) / ((terminalSize d / 2).factorial : ℝ) := by
  let K := 1 + Amax * Cmax ^ 2 / 2
  let a : ℝ := (9 / 10) / (2 * Real.pi)
  have ha : 0 < a := by dsimp [a]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hg : 0 < 1 - terminalExponent := sub_pos.mpr terminalExponent_lt_one
  have hlim : Tendsto (fun t : ℝ => Real.exp ((1 - terminalExponent) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hg).mpr tendsto_id)
  have h := Real.tendsto_log_atTop.eventually ((tendsto_atTop.1 hlim (160 * K ^ 2 / a)).and
    (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨M₀, fun {s} hs d hA hC m hb => ?_⟩
  let M := s.2.1
  let t := Real.log M
  let n := terminalSize d / 2
  let e := Real.exp (terminalExponent * t)
  obtain ⟨⟨hlarge, ht⟩, hM⟩ := hM₀ M hs
  change 160 * K ^ 2 / a ≤ Real.exp ((1 - terminalExponent) * t) at hlarge
  change 1 ≤ t at ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hc : 0 ≤ d.C := (zero_le_one.trans d.allowed.2.2.2.2.2.2.1.le)
  have hA₀ : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hn : (n : ℝ) ≤ K * t := by
    rw [show n = ⌈d.A * d.C ^ 2 * t / 2⌉₊ from terminalSize_half d]
    refine (Nat.ceil_lt_add_one (show 0 ≤ d.A * d.C ^ 2 * t / 2 by positivity)).le.trans ?_
    calc
      d.A * d.C ^ 2 * t / 2 + 1 ≤ Amax * Cmax ^ 2 * t / 2 + t := by gcongr
      _ = K * t := by dsimp [K]; ring
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (mul_nonneg terminalExponent_pos.le ht₀.le)
  have hMe : 160 * K ^ 2 * e ≤ a * M := by
    have hc' : 160 * K ^ 2 ≤ a * Real.exp ((1 - terminalExponent) * t) := by
      simpa only [mul_comm a] using (div_le_iff₀ ha).mp hlarge
    have hp := mul_le_mul_of_nonneg_right hc' (zero_le_one.trans he)
    rw [mul_assoc a, show Real.exp ((1 - terminalExponent) * t) * e = M by
      rw [show e = Real.exp (terminalExponent * t) from rfl, ← Real.exp_add,
        show (1 - terminalExponent) * t + terminalExponent * t = t by ring, Real.exp_log hMpos]] at hp
    exact hp
  have hm : a * M * t ^ 3 ≤ (m : ℝ) := by
    have hmin : 0.9 * t ≤ IdleLaw.mass s m := by
      have hl := hb.1
      have hc₁ : (1 : ℝ) ≤ d.C := d.allowed.2.2.2.2.2.2.1.le
      have hh : (0.9 : ℝ) * t ≤ 0.9 * d.C * t := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hc₁) ht₀.le
      exact hh.trans (by simpa [length₂, Real.sqrt_sq ht₀.le, t, M] using hl)
    have hp : 0 < M * t ^ 2 := by positivity
    have hs' : spacing s = 2 * Real.pi / (M * t ^ 2) := rfl
    unfold IdleLaw.mass at hmin
    rw [hs', ← mul_div_assoc, le_div_iff₀ hp] at hmin
    apply (le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) * Real.pi by positivity))
    calc
      a * M * t ^ 3 * (2 * Real.pi) = 0.9 * t * (M * t ^ 2) := by
        dsimp [a]
        field_simp; ring
      _ ≤ (m : ℝ) * (2 * Real.pi) := hmin
  apply terminalFit_of_debit d m hb ht
  change 80 * (n : ℝ) ^ 2 * (1 + e) ≤ (m : ℝ)
  calc
    80 * (n : ℝ) ^ 2 * (1 + e) ≤ 80 * (K * t) ^ 2 * (2 * e) := by gcongr; linarith
    _ = (160 * K ^ 2 * e) * t ^ 2 := by ring
    _ ≤ (a * M) * t ^ 2 := mul_le_mul_of_nonneg_right hMe (sq_nonneg t)
    _ ≤ a * M * t ^ 3 := by gcongr; nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
    _ ≤ (m : ℝ) := hm

/-- The main and terminal ranges are disjoint uniformly at large mass for
meshes with a positive lower bound on the main threshold fraction. -/
theorem terminal_not_main_largeMass (Cmax xMin : ℝ) (hxMin : 0 < xMin) :
    ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      d.C ≤ Cmax → xMin ≤ d.x₀ → ∀ m, boundary d m → ¬ main d m := by
  have hl := (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 1) (Cmax / xMin + 1)).and
    (eventually_ge_atTop (1 : ℝ))
  have h := (Real.tendsto_log_atTop.eventually hl).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h
  refine ⟨M₀, fun {s} hs d hC hx m hb hm => ?_⟩
  obtain ⟨⟨hlarge, ht⟩, hM⟩ := hM₀ s.2.1 hs
  let t := Real.log s.2.1
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hM₀' : 0 < s.2.1 := zero_lt_one.trans_le hM
  have hsmall : Cmax * t < xMin * s.2.1 := by
    change Cmax / xMin + 1 ≤ Real.exp t / t ^ 1 at hlarge
    rw [pow_one, Real.exp_log hM₀', le_div_iff₀ ht₀] at hlarge
    have hp := mul_le_mul_of_nonneg_left hlarge hxMin.le
    have hes : xMin * ((Cmax / xMin + 1) * t) = (Cmax + xMin) * t := by
      rw [← mul_assoc, mul_add, mul_comm xMin (_ / _), div_mul_cancel₀ _ hxMin.ne', mul_one]
    rw [hes] at hp
    nlinarith [mul_pos hxMin ht₀]
  have hbound : IdleLaw.mass s m ≤ d.C * t := by
    simpa [length₂, Real.sqrt_sq ht₀.le, t] using hb.2
  exact (not_lt_of_ge hm.1) (hbound.trans_lt (calc
    d.C * t ≤ Cmax * t := mul_le_mul_of_nonneg_right hC ht₀.le
    _ < xMin * s.2.1 := hsmall
    _ ≤ d.x₀ * s.2.1 := mul_le_mul_of_nonneg_right hx hM₀'.le))

end QG.Scalar.Microscopic
