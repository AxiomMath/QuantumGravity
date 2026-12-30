import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordBlockPhysical

/-! Omitted mass under the original last-block walk. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

open MainMassReference MainMassDrift MainMassTruncation MainWordTemperature
open private consEquiv consEquiv_apply transition_nonneg transition_ofReal_total pathWeight_ofReal_total
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private index_eq_cavity_sum from QG.Scalar.BlackHoles.Microscopic.Residence.CavityTraceComparison
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The mass excised from the actual, state-dependent path law. -/
def omittedPathWeight (g : Gates F d) (good : ℕ → IdleLaw.Word → Prop) (n m : ℕ) : ℝ≥0∞ :=
  ∑' w : WordPath n, if Along good n m w then 0 else ENNReal.ofReal (pathWeight g n m w)

/-- An incoming-state-dependent first-failure union bound, with the
invariant propagated only on positive, retained transitions. -/
theorem omittedPathWeight_le (g : Gates F d) (good : ℕ → IdleLaw.Word → Prop)
    (safe : ℕ → ℕ → Prop) (ε : ℝ≥0∞)
    (hstep : ∀ n m, safe (n + 1) m →
      (∑' a, if good m a then 0 else ENNReal.ofReal (transition g m a)) ≤ ε)
    (hnext : ∀ n m a, safe (n + 1) m → good m a → 0 < transition g m a → safe n (m - index a))
    {n m : ℕ} (hsafe : safe n m) : omittedPathWeight g good n m ≤ (n : ℝ≥0∞) * ε := by
  induction n generalizing m with
  | zero => simp [omittedPathWeight, Along]
  | succ n ih =>
    unfold omittedPathWeight
    rw [← (consEquiv n).tsum_eq, ENNReal.tsum_prod']
    simp only [consEquiv_apply, Along, Fin.cons_zero, Fin.tail_cons, pathWeight]
    calc
      _ ≤ ∑' a, ((if good m a then 0 else ENNReal.ofReal (transition g m a)) +
          ENNReal.ofReal (transition g m a) * ((n : ℝ≥0∞) * ε)) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        have hnonneg := transition_nonneg g m a
        by_cases ha : good m a
        · simp only [ha, true_and, ite_true, zero_add]
          by_cases hp : 0 < transition g m a
          · have htail := ih (hnext n m a hsafe ha hp)
            have he (w : WordPath n) :
                (if Along good n (m - index a) w then 0 else
                  ENNReal.ofReal (transition g m a * pathWeight g n (m - index a) w)) =
                ENNReal.ofReal (transition g m a) * (if Along good n (m - index a) w then 0 else
                  ENNReal.ofReal (pathWeight g n (m - index a) w)) := by
              split_ifs <;> simp only [mul_zero, ENNReal.ofReal_mul hnonneg]
            simp_rw [he, ENNReal.tsum_mul_left]
            exact mul_le_mul_of_nonneg_left htail zero_le
          · have hzero := le_antisymm (le_of_not_gt hp) hnonneg
            simp [hzero]
        · simp only [ha, false_and, ite_false, ENNReal.ofReal_mul hnonneg, ENNReal.tsum_mul_left,
            pathWeight_ofReal_total, mul_one]
          exact le_self_add
      _ ≤ (n.succ : ℝ≥0∞) * ε := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, transition_ofReal_total, one_mul,
          Nat.cast_succ, add_mul, one_mul, add_comm]
        exact add_le_add_right (hstep n m hsafe) _

/-- The physical energy debit dominates the count times the lower main
frequency, including the full allocation of the original word. -/
theorem count_le_scaledDebit (hM : 0 < s.2.1) (hL : 0 < length₂ s) {a : ℝ}
    (hlo : a ≤ d.low) {w : IdleLaw.Word} (hw : part w (mainBins d)) :
    a * (wordCount d w : ℝ) ≤ scaledDebit s s.2.1 w := by
  calc
    _ = ∑ i : mainBins d, a * (w i.val : ℝ) := by
      rw [← Finset.mul_sum, wordCount, Nat.cast_sum]
      congr 1
      exact (Finset.sum_coe_sort (mainBins d) (fun i : Bin => (w i : ℝ))).symm
    _ ≤ ∑ i : mainBins d, scaledFrequency s i.val.2 * (w i.val : ℝ) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact hlo.trans ((mem_mainBins_iff d hM hL i.val).mp i.property).2.1
    _ = _ := by
      rw [scaledDebit, IdleLaw.mass, index_eq_cavity_sum hw, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold scaledFrequency IdleLaw.mass
      push_cast
      ring

/-- With a deterministic lower main-range margin covering every
retained debit, the actual mass excluded by the count cutoff is at
most the sum of the true single-contact trace tails. -/
theorem eventually_clippedPath_omitted (ρ a xlo H K : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hxlo : 0 < xlo) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → a ≤ d.low → xlo ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      ∀ {F : Barrier} (g : Gates F d) (n m : ℕ) (xhi : ℝ),
        IdleLaw.mass s m ≤ 2 * s.2.1 → IdleLaw.mass s m / s.2.1 ≤ xhi →
        d.x₀ * s.2.1 + (n : ℝ) * (H * C * length₂ s / s.2.1) ≤ IdleLaw.mass s m →
        omittedPathWeight g (Clipped d xlo xhi C) n m ≤
          (n : ℝ≥0∞) * ENNReal.ofReal (11 * Real.exp (-4 * length₂ s)) := by
  obtain ⟨B, hB, M₁, htail⟩ := main_clippedDebit_uniform ρ a xlo H K hρ ha hxlo hH hK
  let C := B / a
  refine ⟨C, div_pos hB ha, max M₁ (Real.exp 1), ?_⟩
  intro s hM₀ d hrate hlo hdx hhi hcard F g n m xhi hmass hmassHi hbudget
  let M := s.2.1
  let L := length₂ s
  let cap := H * C * L / M
  have hM₁ : Real.exp 1 ≤ M := (le_max_right _ _).trans hM₀
  have hM : 0 < M := (Real.exp_pos 1).trans_le hM₁
  have hlog : 1 ≤ Real.log M := (Real.le_log_iff_exp_le hM).mpr hM₁
  have hL : 0 < length₂ s := sq_pos_of_pos (zero_lt_one.trans_le hlog)
  have hspace : 0 ≤ spacing s := (div_pos (by positivity) (mul_pos hM hL)).le
  have hcap : 0 ≤ cap := div_nonneg (mul_nonneg (mul_nonneg hH (div_nonneg hB.le ha.le)) hL.le) hM.le
  let safe (k j : ℕ) := d.x₀ * M + (k : ℝ) * cap ≤ IdleLaw.mass s j ∧
    IdleLaw.mass s j ≤ 2 * M ∧ IdleLaw.mass s j / M ≤ xhi
  have hsource (k j : ℕ) (hj : safe k j) : main d j ∧ IdleLaw.mass s j / M ∈ Icc xlo xhi := by
    have hm : main d j :=
      ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hcap)).trans hj.1, hj.2.1⟩
    exact ⟨hm, (le_div_iff₀ hM).mpr ((mul_le_mul_of_nonneg_right hdx hM.le).trans hm.1), hj.2.2⟩
  refine omittedPathWeight_le g _ safe _ ?_ ?_ (show safe n m from ⟨hbudget, hmass, hmassHi⟩)
  · intro k j hj
    obtain ⟨hm, hx⟩ := hsource (k + 1) j hj
    refine (ENNReal.tsum_le_tsum fun w => ?_).trans
      (htail ((le_max_left _ _).trans hM₀) d hrate hlo hdx hhi hcard g j hm).1
    by_cases hgood : Clipped d xlo xhi C j w
    · simp only [hgood, ite_true, zero_le]
    · by_cases hp : 0 < transition g j w
      · have hw : part w (mainBins d) := by
          rw [mainBins_eq_allocated g.slots hM hL hm]
          exact (stationaryTransition_ordinary (Or.inl hm) hp).2
        have hcharge := (stationaryTransition_charge hp).1
        have hcount : C * L < (wordCount d w : ℝ) :=
          lt_of_not_ge (fun hc => hgood ⟨hm, hx, hw, hc, hcharge⟩)
        have he : a * (C * L) = B * L := by unfold C; field_simp
        have hdebit : B * length₂ s < scaledDebit s s.2.1 w := by
          change B * L < scaledDebit s M w
          rw [← he]
          exact (mul_lt_mul_of_pos_left hcount ha).trans_le (count_le_scaledDebit hM hL hlo hw)
        simp only [hgood, upperDebitIndicator, hdebit, ite_false, ite_true, one_mul, le_rfl]
      · have hzero := le_antisymm (le_of_not_gt hp) (transition_nonneg g j w)
        simp [hzero]
  · intro k j w hj hg _
    have hd := mainDebit_le hM hL hH hhi hg.2.2.1 hg.2.2.2.1
    have he : IdleLaw.mass s (j - index w) = IdleLaw.mass s j - IdleLaw.mass s (index w) := by
      simp only [IdleLaw.mass, Nat.cast_sub hg.2.2.2.2, sub_mul]
    have hmono := mass_mono hspace (Nat.sub_le j (index w))
    refine ⟨?_, hmono.trans hj.2.1, (div_le_div_of_nonneg_right hmono hM.le).trans hj.2.2⟩
    have hb := hj.1
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    rw [he]
    change _ ≤ cap at hd
    linarith only [hb, hd]

end QG.Scalar.Microscopic.MainWordBlock
