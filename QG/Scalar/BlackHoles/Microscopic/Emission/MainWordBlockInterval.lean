import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlockWindow
import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlockOmitted
import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBinFloors

/-! The frozen interval bound on the true retained terminal-score event. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.AutonomousMomentBudget
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

open MainWordAffineWindow MainGeometricSmallWindow
open private frozenBinRatio_pos_lt_one from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private def frozenPathEquiv (g : Gates F d) (m n : ℕ) :
    (Fin n → (g.slots.I m) → ℕ) ≃ {w : WordPath n // ∀ t, part (w t) (g.slots.I m)} :=
  (Equiv.piCongrRight fun _ => frozenOccupationWordEquiv g m).trans Equiv.subtypePiEquivPi.symm

private theorem frozenWordWeight_pos (g : Gates F d) (hs : 0 < spacing s) {m : ℕ}
    (hm : 0 < m) {a : IdleLaw.Word} (ha : part a (g.slots.I m)) : 0 < frozenWordWeight g m a := by
  rw [frozenWordWeight_eq_geometric g hs hm ha]
  exact Finset.prod_pos fun i _ =>
    mul_pos (sub_pos.mpr (frozenBinRatio_pos_lt_one g hs hm i).2)
      (pow_pos (frozenBinRatio_pos_lt_one g hs hm i).1 _)

private theorem frozenWeight_zero_offSupport (g : Gates F d) (hs : 0 < spacing s) {m n : ℕ}
    (hm : 0 < m) {w : WordPath n} (hw : ¬ ∀ t, part (w t) (g.slots.I m)) :
    frozenWeight (frozenWordWeight g m) w = 0 := by
  push Not at hw
  obtain ⟨t, h⟩ := hw
  have ht : 0 < 2 * d.rate * IdleLaw.mass s m :=
    mul_pos (mul_pos (by norm_num) d.allowed.2.2.2.2.1.1) (mul_pos (Nat.cast_pos.mpr hm) hs)
  apply Finset.prod_eq_zero (Finset.mem_univ t)
  simp [frozenWordWeight, conditional, ht.not_ge, h]

private theorem frozenBlockWeight_nonneg (g : Gates F d) (hs : 0 < spacing s) {m n : ℕ}
    (hm : 0 < m) (a : Fin n → (g.slots.I m) → ℕ) : 0 ≤ frozenBlockWeight g m a := by
  rw [frozenBlockWeight_eq_wordWeight g hs hm]
  exact Finset.prod_nonneg fun t _ => (frozenWordWeight_pos g hs hm (frozenOccupationWordEquiv g m (a t)).property).le

private theorem frozenPath_event_eq (g : Gates F d) (hs : 0 < spacing s) {m n : ℕ}
    (hm : 0 < m) (event : WordPath n → Prop) :
    (∑' w, if event w then ENNReal.ofReal (frozenWeight (frozenWordWeight g m) w) else 0) =
      ENNReal.ofReal (frozenBlockProbability g m (fun a => event (frozenPathEquiv g m n a).val)) := by
  let S := {w : WordPath n | ∀ t, part (w t) (g.slots.I m)}
  let f (w : WordPath n) := if event w then ENNReal.ofReal (frozenWeight (frozenWordWeight g m) w) else 0
  let E : (Fin n → (g.slots.I m) → ℕ) ≃ S := frozenPathEquiv g m n
  have hsub : (∑' w : S, f w.val) = ∑' w, f w := by
    refine (tsum_subtype S f).trans ?_
    apply tsum_congr
    intro w
    by_cases hw : ∀ t, part (w t) (g.slots.I m)
    · simp only [Set.indicator_of_mem (show w ∈ S from hw)]
    · rw [Set.indicator_of_notMem (show w ∉ S from hw)]
      simp [f, frozenWeight_zero_offSupport g hs hm hw]
  have hE (a : Fin n → (g.slots.I m) → ℕ) :
      frozenWeight (frozenWordWeight g m) (E a).val = frozenBlockWeight g m a :=
    (frozenBlockWeight_eq_wordWeight g hs hm a).symm
  change (∑' w, f w) = _
  rw [← hsub, ← E.tsum_eq (fun w : S => f w.val)]
  simp only [f, hE]
  unfold frozenBlockProbability
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · congr 1
    funext a
    split_ifs <;> simp
  · intro a
    split_ifs <;> first | exact frozenBlockWeight_nonneg g hs hm a | exact le_rfl
  · apply (hasSum_frozenBlockWeight g hs (n := n) hm).summable.of_nonneg_of_le
    · intro a
      split_ifs <;> first | exact frozenBlockWeight_nonneg g hs hm a | exact le_rfl
    · intro a
      split_ifs <;> first | exact le_rfl | exact frozenBlockWeight_nonneg g hs hm a

/-- The full frozen product has unit mass on the original word paths. -/
theorem frozenPathWeight_total (g : Gates F d) (hs : 0 < spacing s) {m n : ℕ} (hm : 0 < m) :
    (∑' w : WordPath n, ENNReal.ofReal (frozenWeight (frozenWordWeight g m) w)) = 1 := by
  have ht := frozenPath_event_eq (n := n) g hs hm (fun _ => True)
  simpa only [ite_true, frozenBlockProbability, (hasSum_frozenBlockWeight g hs (n := n) hm).tsum_eq,
    ENNReal.ofReal_one] using ht

/-- The affine score written on the original word paths. -/
def frozenPathScore (g : Gates F d) (m : ℕ) {n : ℕ} (shift : ℝ) (w : WordPath n) : ℝ :=
  shift - Real.log (frozenWeight (frozenWordWeight g m) w) -
    (d.rate * IdleLaw.mass s m ^ 2 - 2 * d.rate * IdleLaw.mass s m * ∑ t, IdleLaw.mass s (index (w t)))

private theorem frozenPathScore_eq (g : Gates F d) (hs : 0 < spacing s) {m n : ℕ}
    (hm : 0 < m) (shift : ℝ) (a : Fin n → (g.slots.I m) → ℕ) :
    frozenPathScore g m shift (frozenPathEquiv g m n a).val = frozenBlockScore g m shift a := by
  have ha (t : Fin n) : (frozenPathEquiv g m n a).val t = (frozenOccupationWordEquiv g m (a t)).val := rfl
  have hpos (t : Fin n) : 0 < frozenWordWeight g m ((frozenOccupationWordEquiv g m (a t)).val) :=
    frozenWordWeight_pos g hs hm (frozenOccupationWordEquiv g m (a t)).property
  unfold frozenPathScore frozenBlockScore frozenWeight
  simp_rw [ha]
  rw [Real.log_prod (fun i _ => (hpos i).ne'), Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  unfold IdleLaw.mass
  ring

/-- For a comparison with a retained path log-error and variation
budget, bound the original terminal-score window. Its width includes
the exact affine terminal-dimension error and rounding cost. -/
theorem actualScoreWindow_le (g : Gates F d) (hs : 0 < spacing s) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (j : g.slots.I m)
    {μlo μhi slopeMin : ℝ} (hμlo : 0 < μlo)
    (hmean : frozenBinRatio g m j / (1 - frozenBinRatio g m j) ∈ Icc μlo μhi)
    (hslopeMin : 0 < slopeMin) (hslope : slopeMin ≤ |frozenBinSlope g m j|)
    (good : ℕ → IdleLaw.Word → Prop)
    {cap δ width : ℝ} (hδ : 0 ≤ δ) (hwidth : 0 ≤ width)
    (hdebit : ∀ k w, good k w → index w ≤ k ∧ IdleLaw.mass s (index w) ≤ cap)
    (hlog : ∀ w, Along good n m w →
      |pathSurprisal g n m w - (-Real.log (frozenWeight (frozenWordWeight g m) w))| ≤ δ)
    (hvar : ∀ event : WordPath n → Prop,
      (∑' w, if event w ∧ Along good n m w then
        ENNReal.ofReal |pathWeight g n m w - frozenWeight (frozenWordWeight g m) w| else 0) ≤
        ENNReal.ofReal (Real.exp δ - 1)) (shift : ℝ) :
    let W := width + δ + d.rate * ((n : ℝ) * cap) ^ 2 + Real.log 2
    (∑' w, if |shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width
        then ENNReal.ofReal (pathWeight g n m w) else 0) ≤
      ENNReal.ofReal ((2 * W / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))) +
        ENNReal.ofReal (Real.exp δ - 1) + omittedPathWeight g good n m := by
  let W := width + δ + d.rate * ((n : ℝ) * cap) ^ 2 + Real.log 2
  let actual (w : WordPath n) :=
    |shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))| ≤ width
  let ideal (w : WordPath n) := frozenPathScore g m shift w ∈ Icc (-W) W
  have hW : 0 ≤ W := by
    have hr := d.allowed.2.2.2.2.1.1.le
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    dsimp only [W]
    positivity
  have hsub (w : WordPath n) (hw : Along good n m w) (ha : actual w) : ideal w := by
    exact abs_le.mp (affine_window_of_retained g _ hs.le hdebit hw (hlog w hw) ha)
  have hfrozen :
      (∑' w, @ite ℝ≥0∞ (ideal w) (Classical.propDecidable _)
        (ENNReal.ofReal (frozenWeight (frozenWordWeight g m) w)) 0) ≤
        ENNReal.ofReal ((2 * W / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))) := by
    have hi : -W ≤ W := by linarith
    rw [frozenPath_event_eq g hs hm ideal]
    simp only [ideal, frozenPathScore_eq g hs hm]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show 2 * W = W - (-W) by ring]
      exact frozenBlockScore_interval_le g hs hm hn j hμlo hmean hslopeMin hslope hi shift)
  change (∑' w, if actual w then ENNReal.ofReal (pathWeight g n m w) else 0) ≤ _
  exact (eventWeight_le_frozen_of_retained g _ n m (Along good n m) actual ideal hsub).trans
    (add_le_add (add_le_add hfrozen (hvar actual)) le_rfl)

end QG.Scalar.Microscopic.MainWordBlock
