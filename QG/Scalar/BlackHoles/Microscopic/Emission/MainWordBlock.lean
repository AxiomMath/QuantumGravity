import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

/-! The last-block comparison on the original stationary word paths. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Test a word at its actual incoming level, including the first and
last contacts of the finite block. -/
def Along (good : ℕ → IdleLaw.Word → Prop) : (n m : ℕ) → WordPath n → Prop
  | 0, _, _ => True
  | n + 1, m, w => good m (w 0) ∧ Along good n (m - index (w 0)) (Fin.tail w)

/-- Evaluate the fixed one-contact law independently at every slot. -/
def frozenWeight (q : IdleLaw.Word → ℝ) {n : ℕ} (w : WordPath n) : ℝ :=
  ∏ i, q (w i)

private theorem abs_neg_sub_neg (a b : ℝ) : |(-a) - (-b)| = |a - b| := by
  rw [show (-a) - (-b) = -(a-b) by ring, abs_neg]

private theorem stepComparison {p q q₀ ε ζ : ℝ} (hq : 0 < q)
    (hε : ε ≤ 1 / 2) (hRatio : |p / q - 1| ≤ ε)
    (hFrozen : |Real.log q - Real.log q₀| ≤ ζ) :
    0 < p ∧ |Real.log p - Real.log q₀| ≤ 2 * ε + ζ := by
  have hdiff : |p - q| ≤ ε * q := by
    have he : (p - q) / q = p / q - 1 := by rw [sub_div, div_self hq.ne']
    rw [← he, abs_div, abs_of_pos hq, div_le_iff₀ hq] at hRatio
    exact hRatio
  obtain ⟨hp, hlog⟩ := QG.Scalar.Evaporation.AutonomousMomentBudget.relativeWordLaw_surprisal hq hε hdiff
  rw [abs_neg_sub_neg] at hlog
  exact ⟨hp, (abs_sub_le _ (Real.log q) _).trans (add_le_add hlog hFrozen)⟩

/-- The true path surprisal and the fixed independent reference differ
by at most the sum of their one-contact log errors on every retained
path. The conditional transition follows the original debit at each
contact. -/
theorem pathSurprisal_sub_frozen (g : Gates F d)
    (q : ℕ → IdleLaw.Word → ℝ) (q₀ : IdleLaw.Word → ℝ)
    (good : ℕ → IdleLaw.Word → Prop) {ε ζ : ℝ} (hε : ε ≤ 1 / 2)
    (hstep : ∀ m a, good m a → 0 < q m a ∧ 0 < q₀ a ∧
      |transition g m a / q m a - 1| ≤ ε ∧
      |Real.log (q m a) - Real.log (q₀ a)| ≤ ζ)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) :
    0 < pathWeight g n m w ∧ 0 < frozenWeight q₀ w ∧
      pathSurprisal g n m w = -Real.log (pathWeight g n m w) ∧
      |pathSurprisal g n m w - (-Real.log (frozenWeight q₀ w))| ≤ (n : ℝ) * (2 * ε + ζ) := by
  induction n generalizing m with
  | zero => simp [pathWeight, pathSurprisal, frozenWeight]
  | succ n ih =>
    obtain ⟨hqa, hq₀a, hratio, hfrozen⟩ := hstep m (w 0) hw.1
    obtain ⟨hp, hlog⟩ := stepComparison hqa hε hratio hfrozen
    obtain ⟨hp', hq', htrue, htail⟩ := ih hw.2
    have hprod : frozenWeight q₀ w = q₀ (w 0) * frozenWeight q₀ (Fin.tail w) := by
      simp only [frozenWeight, Fin.prod_univ_succ, Fin.tail_def]
    refine ⟨mul_pos hp hp', hprod.symm ▸ mul_pos hq₀a hq', ?_, ?_⟩
    · rw [pathSurprisal, pathWeight, Real.log_mul hp.ne' hp'.ne', htrue, neg_add]
    · rw [pathSurprisal, hprod, Real.log_mul hq₀a.ne' hq'.ne', neg_add, add_sub_add_comm]
      calc
        _ ≤ |(-Real.log (transition g m (w 0))) - (-Real.log (q₀ (w 0)))| +
              |pathSurprisal g n (m - index (w 0)) (Fin.tail w) -
                (-Real.log (frozenWeight q₀ (Fin.tail w)))| := abs_add_le _ _
        _ ≤ (2 * ε + ζ) + (n : ℝ) * (2 * ε + ζ) :=
          add_le_add (by simpa only [abs_neg_sub_neg] using hlog) htail
        _ = _ := by push_cast; ring

private theorem abs_exp_sub_one_le {x B : ℝ} (h : |x| ≤ B) :
    |Real.exp x - 1| ≤ Real.exp B - 1 := by
  have hB := (abs_nonneg x).trans h
  have hlo : Real.exp (-B) ≤ Real.exp x := Real.exp_le_exp.mpr (abs_le.mp h).1
  have hhi : Real.exp x ≤ Real.exp B := Real.exp_le_exp.mpr (abs_le.mp h).2
  have h₁ : 1 ≤ Real.exp B := Real.one_le_exp_iff.mpr hB
  have h₂ : 0 ≤ Real.exp B - 1 := sub_nonneg.mpr h₁
  have h₃ : 1 - Real.exp (-B) ≤ Real.exp B - 1 := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp B := Real.exp_pos B
    have hS : 0 ≤ (Real.exp B - 1) ^ 2 := sq_nonneg _
    have hI : (Real.exp B)⁻¹ * Real.exp B = 1 := inv_mul_cancel₀ he.ne'
    apply le_of_mul_le_mul_right _ he
    nlinarith only [hS, hI]
  exact abs_le.mpr ⟨by linarith only [hlo, h₃], by linarith only [hhi]⟩

/-- From the path log error, bound the relative change of the actual
stationary path probability against the independent reference. -/
theorem pathWeight_sub_frozen {p q B : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : |Real.log p - Real.log q| ≤ B) :
    |p - q| ≤ (Real.exp B - 1) * q := by
  have he : Real.exp (Real.log p - Real.log q) = p / q := by
    rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
  have h' := abs_exp_sub_one_le h
  have hdiv : (p - q) / q = p / q - 1 := by rw [sub_div, div_self hq.ne']
  rw [he, ← hdiv, abs_div, abs_of_pos hq, div_le_iff₀ hq] at h'
  exact h'

open private dimension_rounding from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

/-- Restrict the path comparison to any set of complete retained
strings. The absolute error is summed without the factor one half. -/
theorem retainedVariation_le (g : Gates F d)
    (q : ℕ → IdleLaw.Word → ℝ) (q₀ : IdleLaw.Word → ℝ)
    (good : ℕ → IdleLaw.Word → Prop) {ε ζ : ℝ} (hε : ε ≤ 1 / 2)
    (hstep : ∀ m a, good m a → 0 < q m a ∧ 0 < q₀ a ∧
      |transition g m a / q m a - 1| ≤ ε ∧
      |Real.log (q m a) - Real.log (q₀ a)| ≤ ζ)
    (n m : ℕ) (event : WordPath n → Prop) :
    (∑' w, if event w ∧ Along good n m w then
      ENNReal.ofReal |pathWeight g n m w - frozenWeight q₀ w| else 0) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (2 * ε + ζ)) - 1) *
        (∑' w : WordPath n, ENNReal.ofReal (frozenWeight q₀ w)) := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  split
  · rename_i h
    obtain ⟨hp, hq, hl, hb⟩ := pathSurprisal_sub_frozen g q q₀ good hε hstep h.2
    rw [hl, abs_neg_sub_neg] at hb
    rw [← ENNReal.ofReal_mul' hq.le]
    exact ENNReal.ofReal_le_ofReal (pathWeight_sub_frozen hp hq hb)
  · exact zero_le

/-- The native level subtraction contributes the exact emitted energy
at every retained word, including the last one. -/
theorem terminalMass_eq_sub_sum {good : ℕ → IdleLaw.Word → Prop}
    (hdebit : ∀ m a, good m a → index a ≤ m)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) :
    mass s (terminalLevel n m w) =
      mass s m - ∑ i, mass s (index (w i)) := by
  induction n generalizing m with
  | zero => simp [terminalLevel]
  | succ n ih =>
    rw [terminalLevel, ih hw.2, Fin.sum_univ_succ]
    simp only [IdleLaw.mass, Nat.cast_sub (hdebit _ _ hw.1), Fin.tail_def]
    ring

/-- The physical terminal logarithmic dimension is approximated by its
affine expansion at the initial mass of the block. The integer rounding
cost is at most log 2 and the true quadratic remainder is explicit. -/
theorem logDimension_affine_error {good : ℕ → IdleLaw.Word → Prop}
    (hdebit : ∀ m a, good m a → index a ≤ m)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) :
    let D := ∑ i, mass s (index (w i))
    |Real.log (dimension d (terminalLevel n m w)) -
      (d.rate * mass s m ^ 2 - 2 * d.rate * mass s m * D)| ≤
        d.rate * D ^ 2 + Real.log 2 := by
  let D := ∑ i, mass s (index (w i))
  have h := dimension_rounding d (terminalLevel n m w)
  change |Real.log (dimension d (terminalLevel n m w)) -
    d.rate * mass s (terminalLevel n m w) ^ 2| ≤ Real.log 2 at h
  rw [terminalMass_eq_sub_sum (s := s) hdebit hw] at h
  change |Real.log (dimension d (terminalLevel n m w)) -
    (d.rate * mass s m ^ 2 - 2 * d.rate * mass s m * D)| ≤ _
  rw [show d.rate * mass s m ^ 2 - 2 * d.rate * mass s m * D =
    d.rate * (mass s m - D) ^ 2 - d.rate * D ^ 2 by ring, sub_sub_eq_add_sub,
    add_sub_right_comm]
  convert (abs_add_le _ (d.rate * D ^ 2)).trans
    (add_le_add h (le_of_eq (abs_of_nonneg
      (mul_nonneg d.allowed.2.2.2.2.1.1.le (sq_nonneg D))))) using 1
  ring

private theorem along_with_massBound {good : ℕ → IdleLaw.Word → Prop}
    {cap : ℝ} (hcap : 0 ≤ cap) (hspace : 0 ≤ spacing s)
    (hdebit : ∀ m a, good m a → index a ≤ m ∧ mass s (index a) ≤ cap)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) {start : ℕ} {budget : ℝ}
    (hstart : mass s m ≤ mass s start) (hbound : mass s start - mass s m + (n : ℝ) * cap ≤ budget) :
    Along (fun j a => good j a ∧ |mass s j - mass s start| ≤ budget) n m w := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    rcases hdebit m (w 0) hw.1 with ⟨hle, hc⟩
    have he : mass s (m - index (w 0)) = mass s m - mass s (index (w 0)) := by
      simp only [IdleLaw.mass, Nat.cast_sub hle, sub_mul]
    have hpos : 0 ≤ mass s (index (w 0)) := mul_nonneg (Nat.cast_nonneg _) hspace
    have hmono : mass s (m - index (w 0)) ≤ mass s start := by
      rw [he]
      linarith
    have hnext : mass s start - mass s (m - index (w 0)) + (n : ℝ) * cap ≤ budget := by
      rw [he]
      push_cast at hbound
      linarith
    refine ⟨⟨hw.1, ?_⟩, ih hw.2 hmono hnext⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hstart)]
    nlinarith only [hbound, show 0 ≤ ((n + 1 : ℕ) : ℝ) * cap by positivity]

/-- Each incoming mass stays within the total block debit allowance of
the original initial mass. This is a deterministic statement on the
retained strings and does not freeze the source level in the true law. -/
theorem along_with_initialMassBound {good : ℕ → IdleLaw.Word → Prop}
    {cap : ℝ} (hcap : 0 ≤ cap) (hspace : 0 ≤ spacing s)
    (hdebit : ∀ m a, good m a → index a ≤ m ∧ mass s (index a) ≤ cap)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) :
    Along (fun j a => good j a ∧ |mass s j - mass s m| ≤ (n : ℝ) * cap) n m w :=
  along_with_massBound hcap hspace hdebit hw le_rfl (by rw [sub_self, zero_add])

end QG.Scalar.Microscopic.MainWordBlock
