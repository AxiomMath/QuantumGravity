import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlock

/-! The original stopped-word window transfers to the affine frozen window. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- For every retained block with uniformly capped debits, the total
physical debit is at most the block length times the per-visit cap. -/
theorem totalDebit_le {good : ℕ → IdleLaw.Word → Prop} {cap : ℝ}
    (hcap : ∀ j a, good j a → IdleLaw.mass s (index a) ≤ cap)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) :
    (∑ i, IdleLaw.mass s (index (w i))) ≤ (n : ℝ) * cap := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℝ) * cap)]
    exact add_le_add (hcap _ _ hw.1) (ih hw.2)

/-- Any original score in the compact window falls in the widened
affine reference window on the same retained string. This uses the
rounded terminal dimension at the actual terminal level. -/
theorem affine_window_of_retained (g : Gates F d) (ref : IdleLaw.Word → ℝ)
    {good : ℕ → IdleLaw.Word → Prop} {cap : ℝ} (hspace : 0 ≤ spacing s)
    (hdebit : ∀ j a, good j a → index a ≤ j ∧ IdleLaw.mass s (index a) ≤ cap)
    {n m : ℕ} {w : WordPath n} (hw : Along good n m w) {δ v width : ℝ}
    (hlog : |pathSurprisal g n m w - (-Real.log (frozenWeight ref w))| ≤ δ)
    (hwindow : |v + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width) :
    let debit := ∑ i, IdleLaw.mass s (index (w i))
    |v - Real.log (frozenWeight ref w) -
      (d.rate * IdleLaw.mass s m ^ 2 - 2 * d.rate * IdleLaw.mass s m * debit)| ≤
      width + δ + d.rate * ((n : ℝ) * cap) ^ 2 + Real.log 2 := by
  let debit := ∑ i, IdleLaw.mass s (index (w i))
  let C := d.rate * IdleLaw.mass s m ^ 2 - 2 * d.rate * IdleLaw.mass s m * debit
  let Q := Real.log (dimension d (terminalLevel n m w))
  let Y := pathSurprisal g n m w
  let Z := -Real.log (frozenWeight ref w)
  have hQ : |Q - C| ≤ d.rate * debit ^ 2 + Real.log 2 :=
    logDimension_affine_error (fun j a hj => (hdebit j a hj).1) hw
  have hdebit₀ : 0 ≤ debit :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) hspace
  have hDebit : d.rate * debit ^ 2 ≤ d.rate * ((n : ℝ) * cap) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hdebit₀ (totalDebit_le (fun j a hj => (hdebit j a hj).2) hw) 2)
      d.allowed.2.2.2.2.1.1.le
  change |v + Z - C| ≤ _
  rw [show v + Z - C = (v + Y - Q) + ((Z - Y) + (Q - C)) by ring]
  calc
    _ ≤ width + (δ + (d.rate * ((n : ℝ) * cap) ^ 2 + Real.log 2)) := by
      refine (abs_add_le _ _).trans (add_le_add hwindow ((abs_add_le _ _).trans ?_))
      rw [abs_sub_comm Z Y]
      exact add_le_add hlog (hQ.trans (add_le_add hDebit le_rfl))
    _ = _ := by ring

private theorem ofReal_pathWeight_le (g : Gates F d) (n m : ℕ) (w : WordPath n) (q : ℝ) :
    ENNReal.ofReal (pathWeight g n m w) ≤
      ENNReal.ofReal q + ENNReal.ofReal |pathWeight g n m w - q| := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  linarith only [le_abs_self (pathWeight g n m w - q)]

/-- An event on the actual word paths is bounded by a reference event,
the variation restricted to retained strings, and the rejected actual
mass. The reference and true laws use the same complete strings. -/
theorem eventWeight_le_frozen_of_retained (g : Gates F d) (ref : IdleLaw.Word → ℝ)
    (n m : ℕ) (kept actual ideal : WordPath n → Prop)
    (h : ∀ w, kept w → actual w → ideal w) :
    (∑' w, if actual w then ENNReal.ofReal (pathWeight g n m w) else 0) ≤
      (∑' w, if ideal w then ENNReal.ofReal (frozenWeight ref w) else 0) +
      (∑' w, if actual w ∧ kept w then
        ENNReal.ofReal |pathWeight g n m w - frozenWeight ref w| else 0) +
      (∑' w, if kept w then 0 else ENNReal.ofReal (pathWeight g n m w)) := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases ha : actual w
  · by_cases hk : kept w
    · simp only [ite_eq_left ha, ite_eq_left hk, ite_eq_left (h w hk ha), ite_eq_left (And.intro ha hk), add_zero]
      exact ofReal_pathWeight_le g n m w (frozenWeight ref w)
    · simp only [ha, hk, and_false, ite_false, ite_true, add_zero]
      exact le_add_self
  · rw [ite_eq_right ha]
    exact zero_le

end QG.Scalar.Microscopic.MainWordBlock
