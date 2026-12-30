import QG.Scalar.BlackHoles.Records.Histories.HistoryAssembly
import QG.Scalar.BlackHoles.Records.Histories.CenteredHistoryCost
import QG.Scalar.BlackHoles.Records.Histories.CenteredLeadingWeight

/-! Quantitative iteration of the two-copy estimate on the actual finite design. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem contactLaw_le_one_on_level (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (k : Fin (s₀+1)) : contactLaw t u s k.val ≤ 1 := by
  rw [← contactLaw_sum t hR u hs]
  exact Finset.single_le_sum (fun j _ => contactLaw_nonneg t hR u s j.val) (Finset.mem_univ k)

/-- After charging the additive terms, iterate the layer estimate and
bound the sum of the errors from all starting levels. -/
theorem selectedHistorySecondMoment_le_of_one_step
    (w : t.Port → ℕ → Fin (s₀+1) → ℝ) {B A : ℝ} {floor m : ℕ}
    (hB : 0 ≤ B) (hA : 1 ≤ A) (hfloor : 0 < floor)
    (hw : ∀ u s, s ≤ s₀ → ∀ k, 0 ≤ w u s k)
    (hsum : ∀ u s, s ≤ s₀ → (∑ k, w u s k) ≤ A)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hstep : ∀ (u : t.Port), u.val < m → ∀ (S : Finset (Path t)) (τ : Path t),
      (∀ π ∈ S, ∀ j : t.Port, u.val+1 ≤ j.val → π j = τ j) →
      ∀ e ≥ floor, selectedHistorySecondMoment t S (u.val+1) e X ≤
        (∑ k ∈ historyParentCounts t u e, w u (historyParentLevel t u e k) k *
          selectedHistorySecondMoment t (S.filter fun π => π u = k)
            u.val (historyParentLevel t u e k) X) + B)
    (S : Finset (Path t)) (hm : m ≤ t.slots*t.rounds)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e : ℕ} (he : floor ≤ e) (he₀ : e ≤ s₀) :
    selectedHistorySecondMoment t S m e X ≤
      historyDiagonal t w S m e X + (s₀+1 : ℝ) * B * m * A ^ m := by
  refine (selectedHistorySecondMoment_iterate t w B hfloor hw X hstep S hm le_rfl τ hS he).trans ?_
  apply add_le_add_right
  refine (Finset.single_le_sum (s := Finset.range (s₀+1)) (a := e) (f := historyAccumulatedError t w B m)
    (fun j _ => historyAccumulatedError_nonneg t w hB hw m j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le he₀))).trans ?_
  exact historyAccumulatedError_sum_le t w hB hA hw hsum m

/-- The trace-zero recursion preserves the corrected diagonal coefficient.
The leading sum is written with the actual path weights on levels above
the floor. -/
theorem selectedHistorySecondMoment_centered_weighted
    (hR : 0 < R) {floor m : ℕ} (hfloor : 0 < floor)
    (hm : m ≤ t.slots*t.rounds)
    (S : Finset (Path t)) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e : ℕ} (he : floor ≤ e) (he₀ : e ≤ s₀)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : Matrix.trace X = 0) :
    let p (u : t.Port) s (k : Fin (s₀+1)) := contactLaw t u s k.val
    let w (u : t.Port) s (k : Fin (s₀+1)) := p u s k *
      (p u s k + 2 / (D d R (max floor s) : ℝ))
    let B := (s₀ + 2 : ℝ) * (s₀+1 : ℝ) *
      (2 * m * Real.sqrt (2*(s₀+1) / (D d R floor : ℝ)) * matrixTraceNorm X) ^ 2 /
      (D d R floor : ℝ)
    selectedHistorySecondMoment t S m e (fun _ => X) ≤
      historyDiagonal t w S m e (fun _ => X) +
        (s₀+1 : ℝ) * B * m * (1 + 2 / (D d R floor : ℝ)) ^ m := by
  let p (u : t.Port) s (k : Fin (s₀+1)) := contactLaw t u s k.val
  let w (u : t.Port) s (k : Fin (s₀+1)) :=
    p u s k * (p u s k + 2 / (D d R (max floor s) : ℝ))
  let B := (s₀ + 2 : ℝ) * (s₀+1 : ℝ) *
    (2 * m * Real.sqrt (2*(s₀+1) / (D d R floor : ℝ)) * matrixTraceNorm X) ^ 2 /
    (D d R floor : ℝ)
  have hw (u) (s : ℕ) (k) : 0 ≤ w u s k := by
    have hp := contactLaw_nonneg t hR u s k.val
    dsimp only [w, p]
    positivity
  have hsum (u) (s : ℕ) (hs : s ≤ s₀) :
      (∑ k, w u s k) ≤ 1 + 2 / (D d R floor : ℝ) := by
    have hD : (D d R floor : ℝ) ≤ (D d R (max floor s) : ℝ) := by
      exact_mod_cast dimension_mono d hR (le_max_left floor s)
    calc
      _ ≤ ∑ k, p u s k * (1 + 2 / (D d R floor : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (contactLaw_nonneg t hR u s k.val)
        exact add_le_add (contactLaw_le_one_on_level t hR u hs k)
          (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast dim_pos d R floor) hD)
      _ = _ := by rw [← Finset.sum_mul, show (∑ k, p u s k) = 1 from contactLaw_sum t hR u hs, one_mul]
  apply selectedHistorySecondMoment_le_of_one_step t w (B := B)
    (by dsimp only [B]; positivity [matrixTraceNorm_nonneg X]) (le_add_of_nonneg_right (by positivity)) hfloor (fun u s _ k => hw u s k) hsum
    (fun _ => X) _ S hm τ hS he he₀
  intro u hu Q σ hQ r hr
  have hone := selectedHistorySecondMoment_succ t hR Q u (hfloor.trans_le hr) (fun _ => X)
  dsimp only at hone
  have hcost := selectedHistory_traceCost_le_of_fixed_suffix t hR Q u hr σ hQ X hX
  refine hone.trans ?_
  apply add_le_add
  · refine Finset.sum_le_sum fun k _ => ?_
    have hpar : floor ≤ historyParentLevel t u r k := hr.trans (Nat.le_add_right _ _)
    rw [show w u (historyParentLevel t u r k) k =
      contactLaw t u (historyParentLevel t u r k) k.val ^ 2 +
      2 * (contactLaw t u (historyParentLevel t u r k) k.val / (D d R (historyParentLevel t u r k) : ℝ)) by
        dsimp [w, p]
        rw [max_eq_right hpar]
        ring]
  · refine hcost.trans ?_
    have hm' : (u.val : ℝ) ≤ m := by exact_mod_cast hu.le
    have ht := matrixTraceNorm_nonneg X
    dsimp only [B]
    gcongr

/-- The trace-zero selected second moment with the maximal numerical path
probability and an explicit additive floor bound. -/
theorem selectedHistorySecondMoment_centered
    (hR : 0 < R) {floor m : ℕ} (hfloor : 0 < floor)
    (hm : m ≤ t.slots*t.rounds)
    (S : Finset (Path t)) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e : ℕ} (he : floor ≤ e) (he₀ : e ≤ s₀)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : Matrix.trace X = 0)
    {Pmax : ℝ} (hPmax : 0 ≤ Pmax) (hprob : ∀ π ∈ S, prior t π m = e → pathLaw t π m ≤ Pmax) :
    let Df := (D d R floor : ℝ)
    let B := (s₀ + 2 : ℝ) * (s₀+1 : ℝ) *
      (2 * m * Real.sqrt (2*(s₀+1) / Df) * matrixTraceNorm X) ^ 2 / Df
    selectedHistorySecondMoment t S m e (fun _ => X) ≤
      (Pmax * (1 + 2 * (s₀+1) / Df) ^ m) * ‖X‖ ^ 2 +
        (s₀+1 : ℝ) * B * m * (1 + 2 / Df) ^ m := by
  let T := S.filter fun π => prior t π m = e
  have hwt := centeredLeadingWeight_sum_le_of_fixed_suffix t hR T hm τ
    (fun π hπ => hS π (Finset.mem_filter.mp hπ).1) floor
    (fun π hπ => (Finset.mem_filter.mp hπ).2.symm ▸ he)
    Pmax hPmax (fun π hπ => hprob π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2)
  have hb := selectedHistorySecondMoment_centered_weighted t hR hfloor hm S τ hS he he₀ X hX
  dsimp only at hb ⊢
  refine hb.trans (add_le_add_left ?_ _)
  unfold historyDiagonal
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (le_of_eq ?_).trans hwt
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hπ' := (Finset.mem_filter.mp hπ).2
  unfold historyWeight
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases hu : u.val < m
  · have hs : floor ≤ prior t π u.val := he.trans (hπ' ▸ prior_antitone t π hu.le)
    simp only [ite_eq_left hu, max_eq_right hs]
  · simp only [ite_eq_right hu]

/-- The uncentered selected second moment has coefficient one on the
identical-path contribution, including path-dependent input combinations. -/
theorem selectedHistorySecondMoment_uncentered
    (hR : 0 < R) {floor m : ℕ} (hfloor : 0 < floor)
    (hm : m ≤ t.slots*t.rounds)
    (S : Finset (Path t)) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e : ℕ} (he : floor ≤ e) (he₀ : e ≤ s₀)
    {a : Type*} [Fintype a] (X : a → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (c : Path t → a → ℂ) (hc : ∀ π j, ‖c π j‖ ≤ 1) :
    let Y (π : Path t) := ∑ j, c π j • X j
    selectedHistorySecondMoment t S m e Y ≤
      (∑ π ∈ S, if prior t π m = e then pathLaw t π m ^ 2 * ‖Y π‖ ^ 2 else 0) +
      (s₀+1 : ℝ) * (4 * (∑ j, matrixTraceNorm (X j)) ^ 2 / (D d R floor : ℝ)) * m := by
  let w (u : t.Port) s (k : Fin (s₀+1)) := contactLaw t u s k.val ^ 2
  let B := 4 * (∑ j, matrixTraceNorm (X j)) ^ 2 / (D d R floor : ℝ)
  let Y (π : Path t) := ∑ j, c π j • X j
  have hw (u s) (_ : s ≤ s₀) (k) : 0 ≤ w u s k := sq_nonneg _
  have hs (u) (s : ℕ) (hs : s ≤ s₀) : (∑ k, w u s k) ≤ 1 := by
    rw [← contactLaw_sum t hR u hs]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [w]
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (contactLaw_le_one_on_level t hR u hs k) (contactLaw_nonneg t hR u s k.val)
  have hloc (u : t.Port) (_ : u.val < m) (Q : Finset (Path t)) (σ : Path t)
      (hQ : ∀ π ∈ Q, ∀ j : t.Port, u.val+1 ≤ j.val → π j = σ j)
      (r : ℕ) (hr : floor ≤ r) :
      selectedHistorySecondMoment t Q (u.val+1) r Y ≤
        (∑ k ∈ historyParentCounts t u r, w u (historyParentLevel t u r k) k *
          selectedHistorySecondMoment t (Q.filter fun π => π u = k) u.val
            (historyParentLevel t u r k) Y) + B :=
    selectedHistorySecondMoment_succ_squared t hR Q u (hfloor.trans_le hr) hr σ hQ X c hc
  have h := selectedHistorySecondMoment_le_of_one_step t w (B := B) (A := 1)
    (by dsimp only [B]; positivity) le_rfl hfloor hw hs Y hloc S hm τ hS he he₀
  have hwprod (π : Path t) : historyWeight t w π m = pathLaw t π m ^ 2 := by
    unfold historyWeight pathLaw
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases hu : u.val < m <;> simp [hu, w]
  simpa only [historyDiagonal, hwprod, one_pow, mul_one, B, Y] using h

end QG.Scalar.Records
