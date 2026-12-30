import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlockEstimate

/-! Conditioning the original cut score on its reached word prefix. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

open private consEquiv consEquiv_apply pathWeight_ofReal_total from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private instance : Unique (WordPath 0) :=
  ⟨⟨Fin.elim0⟩, fun _ => funext fun j => Fin.elim0 j⟩

/-- Chronological concatenation of `k` prefix words and `n` final words.
The length is written `n + k` so induction removes the first prefix word. -/
def pathJoinEquiv (n : ℕ) : (k : ℕ) → WordPath k × WordPath n ≃ WordPath (n + k)
  | 0 => Equiv.uniqueProd (WordPath n) (WordPath 0)
  | k + 1 =>
    ((consEquiv k).symm.prodCongr (Equiv.refl (WordPath n))).trans
      ((Equiv.prodAssoc IdleLaw.Word (WordPath k) (WordPath n)).trans
        (((Equiv.refl IdleLaw.Word).prodCongr (pathJoinEquiv n k)).trans (consEquiv (n + k))))

private theorem pathJoinEquiv_cons {k n : ℕ} (a : IdleLaw.Word) (u : WordPath k) (v : WordPath n) :
    pathJoinEquiv n (k + 1) (Fin.cons a u, v) = Fin.cons a (pathJoinEquiv n k (u, v)) := by
  have h : (consEquiv k).symm (Fin.cons a u) = (a, u) :=
    (consEquiv k).symm_apply_apply (a, u)
  change consEquiv (n + k) (((consEquiv k).symm (Fin.cons a u)).1,
    pathJoinEquiv n k (((consEquiv k).symm (Fin.cons a u)).2, v)) = _
  rw [h, consEquiv_apply]

/-- The combined path uses the actual terminal source and preserves
the product of transition weights and the sum of surprisals. -/
theorem pathJoin_original (g : Gates F d) {k n : ℕ} (m : ℕ) (u : WordPath k) (v : WordPath n) :
    let j := terminalLevel k m u
    let w := pathJoinEquiv n k (u, v)
    terminalLevel (n + k) m w = terminalLevel n j v ∧
    pathWeight g (n + k) m w = pathWeight g k m u * pathWeight g n j v ∧
    pathSurprisal g (n + k) m w = pathSurprisal g k m u + pathSurprisal g n j v := by
  induction k generalizing m with
  | zero => simp [pathJoinEquiv, terminalLevel, pathWeight, pathSurprisal]
  | succ k ih =>
    have hjoin := pathJoinEquiv_cons (u 0) (Fin.tail u) v
    rw [Fin.cons_self_tail] at hjoin
    dsimp only
    rw [hjoin]
    simp only [Nat.add_succ, terminalLevel, pathWeight, pathSurprisal, Fin.cons_zero, Fin.tail_cons]
    obtain ⟨ht, hp, hlog⟩ := ih (m - index (u 0)) (Fin.tail u)
    exact ⟨ht, (congrArg (IdleLaw.transition g m (u 0) * ·) hp).trans (mul_assoc _ _ _).symm,
      (congrArg (-Real.log (IdleLaw.transition g m (u 0)) + ·) hlog).trans (add_assoc _ _ _).symm⟩

/-- Probability of the original terminal-score interval in the complete
length-`n` path law. -/
def scoreWindowMass (g : Gates F d) (n m : ℕ) (shift width : ℝ) : ℝ≥0∞ :=
  ∑' w, if |shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width
    then ENNReal.ofReal (pathWeight g n m w) else 0

private theorem scoreWindowMass_le_one (g : Gates F d) (n m : ℕ) (shift width : ℝ) :
    scoreWindowMass g n m shift width ≤ 1 := by
  unfold scoreWindowMass
  refine (ENNReal.tsum_le_tsum fun w => ?_).trans_eq (pathWeight_ofReal_total g n m)
  split_ifs <;> first | exact le_rfl | exact zero_le

/-- Condition the original terminal-score interval on the full true
prefix. The prefix surprisal is the additive shift of the last block. -/
theorem scoreWindowMass_prefix (g : Gates F d) (k n m : ℕ) (shift width : ℝ) :
    scoreWindowMass g (n + k) m shift width = ∑' u : WordPath k,
      ENNReal.ofReal (pathWeight g k m u) *
        scoreWindowMass g n (terminalLevel k m u) (shift + pathSurprisal g k m u) width := by
  let f (w : WordPath (n + k)) :=
    if |shift + pathSurprisal g (n + k) m w - Real.log (dimension d (terminalLevel (n + k) m w))| ≤ width
      then ENNReal.ofReal (pathWeight g (n + k) m w) else 0
  change (∑' w, f w) = _
  rw [← (pathJoinEquiv n k).tsum_eq f, ENNReal.tsum_prod']
  apply tsum_congr
  intro u
  rw [scoreWindowMass, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  obtain ⟨ht, hp, hlog⟩ := pathJoin_original g m u v
  unfold f
  rw [ht, hp, hlog, ← add_assoc, ENNReal.ofReal_mul (pathWeight_nonneg g k m u), mul_ite, mul_zero]

/-- Probability of prefixes whose actual terminal level fails the
incoming test for the last block. -/
def failedPrefixMass (g : Gates F d) (k m : ℕ) (good : ℕ → Prop) : ℝ≥0∞ :=
  ∑' u : WordPath k, if good (terminalLevel k m u) then 0 else ENNReal.ofReal (pathWeight g k m u)

/-- A bound uniform in the accumulated score averages against the original
prefix probabilities. The remaining mass is the true failed-prefix mass. -/
theorem scoreWindowMass_le_of_prefix (g : Gates F d) (k n m : ℕ) (shift width : ℝ)
    (good : ℕ → Prop) (bound : ℝ≥0∞)
    (hbound : ∀ j, good j → ∀ v, scoreWindowMass g n j v width ≤ bound) :
    scoreWindowMass g (n + k) m shift width ≤ bound + failedPrefixMass g k m good := by
  rw [scoreWindowMass_prefix]
  calc
    _ ≤ ∑' u : WordPath k, (ENNReal.ofReal (pathWeight g k m u) * bound +
        (if good (terminalLevel k m u) then 0 else ENNReal.ofReal (pathWeight g k m u))) := by
      refine ENNReal.tsum_le_tsum fun u => ?_
      by_cases h : good (terminalLevel k m u)
      · rw [ite_eq_left h, add_zero]
        exact mul_le_mul_of_nonneg_left (hbound _ h _) zero_le
      · rw [ite_eq_right h]
        exact ((mul_le_mul_of_nonneg_left (scoreWindowMass_le_one g n _ _ _) zero_le).trans_eq
          (mul_one _)).trans le_add_self
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, pathWeight_ofReal_total, one_mul, failedPrefixMass]

/-- Averaging against the law of an independent shift preserves any bound
that is uniform in the shift. -/
theorem lintegral_scoreWindowMass_le (g : Gates F d) (n m : ℕ) (width : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {bound : ℝ≥0∞}
    (hbound : ∀ v, scoreWindowMass g n m v width ≤ bound) :
    (∫⁻ v, scoreWindowMass g n m v width ∂μ) ≤ bound := by
  calc
    _ ≤ ∫⁻ _ : ℝ, bound ∂μ := lintegral_mono hbound
    _ = bound := by rw [lintegral_const, measure_univ, mul_one]

end QG.Scalar.Microscopic.MainWordBlock
