import QG.Scalar.Fields.Newton.Activation.HighApproxTaylor

/-! Order bounds for a Taylor polynomial of a centred operator. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

variable {I : Set ℝ} {L : ℕ → ℝ} {k : ℕ}

private theorem high_order_finset_sum {A : ℕ → ℝ → ℕ → EndJ} {d : ℕ}
    (hL : Tendsto L atTop atTop) (S : Finset ℕ)
    (hA : ∀ j ∈ S, HighOrder c I L d (fun n s => A n s j)) :
    HighOrder c I L d (fun n s => ∑ j ∈ S, A n s j) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (HighOrder.zero (c := c) (I := I) (k := d) hL)
  | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hA j (Finset.mem_insert_self ..)).add
        (ih fun i hi => hA i (Finset.mem_insert_of_mem hi)) hL

/-- The Taylor polynomial retains its prescribed centre, first and
second coefficients. All other terms have order at least three. -/
theorem high_taylor_order (hL : Tendsto L atTop atTop) (hk : 3 ≤ k)
    {Y B D : ℕ → ℝ → EndJ} {u : ℕ → ℝ → ℕ → ℝ}
    (hU : ∀ j < k, ∀ ξ > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ I, |u n s j| ≤ (L n)^ξ) :
    let e (n : ℕ) : ℂ := ((L n)⁻¹ : ℝ)
    HighOrder c I L 1 (fun n s => e n • B n s) →
    HighOrder c I L 2 (fun n s => (e n)^2 • D n s) →
    HighOrder c I L 1 Y →
    HighOrder c I L 3 (fun n s => Y n s - (e n • B n s + (e n)^2 • D n s)) →
    let C₁ (n : ℕ) (s : ℝ) := e n • ((u n s 1 : ℂ) • B n s)
    let C₂ (n : ℕ) (s : ℝ) :=
      (e n)^2 • ((u n s 1 : ℂ) • D n s + (u n s 2 : ℂ) • (B n s * B n s))
    HighOrder c I L 1 C₁ ∧ HighOrder c I L 2 C₂ ∧
      HighOrder c I L 3 (fun n s => (∑ j ∈ Finset.range k, (u n s j : ℂ) • (Y n s)^j) -
        ((u n s 0 : ℂ) • 1 + C₁ n s + C₂ n s)) := by
  intro e hB hD hY hTail C₁ C₂
  let X (n : ℕ) (s : ℝ) := e n • B n s
  let Z (n : ℕ) (s : ℝ) := (e n)^2 • D n s
  have hX : HighOrder c I L 1 X := hB
  have hZ : HighOrder c I L 2 Z := hD
  have hU₁ := hU 1 (by omega)
  have hU₂ := hU 2 (by omega)
  have hXX (n : ℕ) (s : ℝ) : X n s * X n s = (e n)^2 • (B n s * B n s) := by
    simp only [X, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
  have hCoeff₁ (n : ℕ) (s : ℝ) : (u n s 1 : ℂ) • X n s = C₁ n s :=
    smul_comm (u n s 1 : ℂ) (e n) (B n s)
  have hCoeff₂ (n : ℕ) (s : ℝ) :
      (u n s 1 : ℂ) • Z n s + (u n s 2 : ℂ) • (X n s * X n s) = C₂ n s := by
    change (u n s 1 : ℂ) • ((e n)^2 • D n s) + (u n s 2 : ℂ) • (X n s * X n s) = _
    rw [hXX, smul_comm (u n s 1 : ℂ) ((e n)^2), smul_comm (u n s 2 : ℂ) ((e n)^2), ← smul_add]
  refine ⟨(hX.smul hU₁ hL).congr (.of_forall fun n s _ => hCoeff₁ n s),
    ((hZ.smul hU₁ hL).add ((hX.mul hX hL).smul hU₂ hL) hL).congr
      (.of_forall fun n s _ => hCoeff₂ n s), ?_⟩
  have hDiff : HighOrder c I L 2 (fun n s => Y n s - X n s) :=
    ((hTail.lower (by decide : 2 ≤ 3) hL).add hZ hL).congr (.of_forall fun n s _ => by
      change (Y n s - (X n s + Z n s)) + Z n s = Y n s - X n s
      abel)
  have hSquare : HighOrder c I L 3 (fun n s => (Y n s)^2 - X n s * X n s) :=
    ((hDiff.mul hY hL).add (hX.mul hDiff hL) hL).congr (.of_forall fun n s _ => by
      simp only [pow_two, sub_mul, mul_sub]
      abel)
  have hHigher : HighOrder c I L 3 (fun n s => ∑ j ∈ Finset.Ico 3 k, (u n s j : ℂ) • (Y n s)^j) := by
    refine high_order_finset_sum hL (Finset.Ico 3 k) ?_
    intro j hj
    obtain ⟨hj₃, hjk⟩ := Finset.mem_Ico.mp hj
    exact ((hY.pow hL j).lower hj₃ hL).smul (hU j hjk) hL
  have hRemainder := ((hTail.smul hU₁ hL).add (hSquare.smul hU₂ hL) hL).add hHigher hL
  refine hRemainder.congr (.of_forall fun n s _ => ?_)
  let f (j : ℕ) := (u n s j : ℂ) • (Y n s)^j
  have hSplit : (∑ j ∈ Finset.range k, f j) =
      (u n s 0 : ℂ) • 1 + (u n s 1 : ℂ) • Y n s + (u n s 2 : ℂ) • (Y n s)^2 +
        ∑ j ∈ Finset.Ico 3 k, f j := by
    rw [← Finset.sum_range_add_sum_Ico f hk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, pow_zero, pow_one]
  change (u n s 1 : ℂ) • (Y n s - (X n s + Z n s)) + (u n s 2 : ℂ) • ((Y n s)^2 - X n s * X n s) +
      (∑ j ∈ Finset.Ico 3 k, f j) = (∑ j ∈ Finset.range k, f j) - ((u n s 0 : ℂ) • 1 + C₁ n s + C₂ n s)
  rw [hSplit, ← hCoeff₁ n s, ← hCoeff₂ n s]
  simp only [smul_sub, smul_add]
  abel

end QG.Scalar.Fields
