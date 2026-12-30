import QG.ScalarModel.Causal
import QG.Recognition.Amplification

/-! Lifting ordinary incident-word phase estimates to the reachable idle tests. -/

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Fields
open ScalarModel

/-- The incident-word errors amplify with the sum of the idle coefficient norms. -/
theorem reachableTest_amplify_norm {c : Constants} {x : Realized c} {R : Type}
    {w : Field x} {d : History} {L M : ℝ} {W : List (List (History × Amp))}
    {v : Idle x.H R} (hv : ReachableTest w d L M W v) (T : Op x.H)
    {η : ℝ} (hη : 0 ≤ η) (hcol : ∀ i : Fin W.length, ‖T (incidentWord w L W[i])‖ ≤ η) :
    ‖Recognition.amplify R T v‖ ≤ η * M := by
  obtain ⟨u, hu, hrepr⟩ := hv.2.2
  let e (i : Fin W.length) := T (incidentWord w L W[i])
  let z (i : Fin W.length) : Idle x.H R :=
    ⟨fun j => u i j • e i, Memℓp.mono ((lp.memℓp (u i)).norm.const_mul ‖e i‖) fun j => by
      rw [norm_smul, mul_comm]⟩
  have hz (i) : ‖z i‖ ≤ η * ‖u i‖ := by
    have hcompare : ‖z i‖ ≤ ‖(η : ℂ) • u i‖ := by
      apply lp.norm_mono (by norm_num)
      intro j
      change ‖u i j • e i‖ ≤ ‖(η : ℂ) • u i j‖
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη, mul_comm η]
      exact mul_le_mul_of_nonneg_left (hcol i) (norm_nonneg _)
    simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη] using hcompare
  have hsum : Recognition.amplify R T v = ∑ i, z i := by
    apply lp.ext
    funext j
    rw [lp.coeFn_sum, Finset.sum_apply, Recognition.amplifyApply, hrepr j, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_smul T (u i j) (incidentWord w L W[i])
  calc
    _ = ‖∑ i, z i‖ := congrArg norm hsum
    _ ≤ ∑ i, ‖z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, η * ‖u i‖ := Finset.sum_le_sum fun i _ => hz i
    _ = η * ∑ i, ‖u i‖ := (Finset.mul_sum ..).symm
    _ ≤ η * M := mul_le_mul_of_nonneg_left hu hη

theorem reachableTest_idle_le {c : Constants} {x : Realized c} {R : Type}
    {w : Field x} {d : History} {L M : ℝ} {W : List (List (History × Amp))}
    {v : Idle x.H R} (hv : ReachableTest w d L M W v) (T : Op x.H)
    {η : ℝ} (hη : 0 ≤ η) (hcol : ∀ i : Fin W.length, ‖T (incidentWord w L W[i])‖ ≤ η) :
    (∑' j, ENNReal.ofReal (‖T (v j)‖ ^ 2)) ≤ ENNReal.ofReal ((η * M) ^ 2) := by
  have hbound := reachableTest_amplify_norm hv T hη hcol
  have hs : HasSum (fun j => ‖T (v j)‖ ^ 2) (‖Recognition.amplify R T v‖ ^ 2) :=
    Recognition.idleSquare (Recognition.amplify R T v)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hbound 2)

/-- Single-word phase tests imply the vacuum and all reachable idle tests with the prescribed limits. -/
theorem phaseTest_of_incidentWords {c : Constants} {x : Realized c}
    {w : Field x} {d : History} {i : ℕ} {f g : ℝ → Amp} {p : ℝ}
    (hword : ∀ s : List (History × Amp), (∀ a ∈ s, Mark d a.1 ∧ Probe c a.2) →
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : ScalarModel.Partition (interior d i), P.mesh < δ →
        ∀ a b, Approximates P f a → Approximates P g b →
        ∀ᶠ n in atTop, ∀ᶠ L in atTop,
          ‖bracketError w d i L P (a n) (b n) p (incidentWord w L s)‖ < η) :
    PhaseTest w d i f g p := by
  intro M W ε hε
  let C := max 1 M
  let η := ε / (2 * C)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hη : 0 < η := div_pos hε (by positivity)
  have hηε : η < ε := (div_lt_iff₀ (by positivity : 0 < 2 * C)).mpr (by nlinarith)
  have hηC : η * C < ε := by
    calc
      η * C = ε / 2 := by dsimp [η]; field_simp
      _ < ε := by linarith
  let V := [] :: W
  have hfamily (j : Fin V.length) :
      ∃ δ : ℝ, 0 < δ ∧
        ∀ P : ScalarModel.Partition (interior d i), P.mesh < δ →
        ∀ a b, Approximates P f a → Approximates P g b →
        ∀ᶠ n in atTop, ∀ᶠ L in atTop,
          (∀ a ∈ V[j], Mark d a.1 ∧ Probe c a.2) →
            ‖bracketError w d i L P (a n) (b n) p (incidentWord w L V[j])‖ < η := by
    by_cases hj : ∀ a ∈ V[j], Mark d a.1 ∧ Probe c a.2
    · obtain ⟨δ, hδ, h⟩ := hword V[j] hj η hη
      refine ⟨δ, hδ, fun P hmesh a b ha hb => ?_⟩
      exact (h P hmesh a b ha hb).mono fun _ hn => hn.mono fun _ hL _ => hL
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ hj' => (hj hj').elim⟩
  choose δ hδ hcolumns using hfamily
  have hV : (Finset.univ : Finset (Fin V.length)).Nonempty := ⟨⟨0, by simp [V]⟩, by simp⟩
  let δmin := Finset.univ.inf' hV δ
  refine ⟨δmin, (Finset.lt_inf'_iff ..).mpr (fun j _ => hδ j), ?_⟩
  intro P hmesh a b ha hb
  have hmesh' (j : Fin V.length) : P.mesh < δ j :=
    hmesh.trans_le (Finset.inf'_le δ (Finset.mem_univ j))
  filter_upwards [eventually_all.mpr fun j => hcolumns j P (hmesh' j) a b ha hb] with n hn
  filter_upwards [eventually_all.mpr hn] with L hL
  let T := bracketError w d i L P (a n) (b n) p
  change ‖T x.o‖ < ε ∧ ∀ (R : Type) [Countable R] (v : Idle x.H R), _ → _
  constructor
  · have hzero := hL ⟨0, by simp [V]⟩ (by simp [V])
    exact (show ‖T x.o‖ < η by simpa [V, incidentWord] using hzero).trans hηε
  · intro R _ v hv
    have hcol (j : Fin W.length) : ‖T (incidentWord w L W[j])‖ ≤ η := by
      have h' := hL (show Fin V.length from j.succ)
      apply le_of_lt
      simpa only [T, V, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] using
        h' (fun k hk => hv.2.1 W[j] (List.getElem_mem j.isLt) k hk)
    have hM : 0 ≤ M := by
      obtain ⟨u, hu, _⟩ := hv.2.2
      exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hu
    have hηM : η * M < ε :=
      (mul_le_mul_of_nonneg_left (le_max_right 1 M) hη.le).trans_lt hηC
    exact (reachableTest_idle_le hv T hη.le hcol).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (pow_lt_pow_left₀ hηM (mul_nonneg hη.le hM) (by decide)))

end QG.Scalar.Fields
