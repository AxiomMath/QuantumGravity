import QG.Scalar.BlackHoles.Records.Histories.HistoryDensity
import QG.Scalar.BlackHoles.Records.Histories.MixerCross

/-! Group selected histories at a positive end by the parent of the last edge. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The parent level for occupation `k` at a port with end level `e`. -/
def historyParentLevel (u : t.Port) (e : ℕ) (k : Fin (s₀ + 1)) : ℕ :=
  e + k.val * t.freq u

theorem historyParentLevel_sub (u : t.Port) (e : ℕ) (k : Fin (s₀ + 1)) :
    historyParentLevel t u e k - k.val * t.freq u = e :=
  Nat.add_sub_cancel _ _

/-- Every path reaching a positive end has the parent given by its occupation. -/
theorem prior_eq_historyParentLevel (π : Path t) (u : t.Port) {e : ℕ}
    (he : 0 < e) (hend : prior t π (u.val + 1) = e) :
    prior t π u.val = historyParentLevel t u e (π u) := by
  rw [prior_succ] at hend
  unfold historyParentLevel
  omega

/-- Distinct occupations at the same port and end give distinct parents. -/
theorem historyParentLevel_injective (u : t.Port) (e : ℕ) :
    Function.Injective (historyParentLevel t u e) := by
  have hf : 0 < t.freq u := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  intro k l h
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_right hf (Nat.add_left_cancel h)

/-- Occupations whose reconstructed parent lies in the initial energy range. -/
def historyParentCounts (u : t.Port) (e : ℕ) : Finset (Fin (s₀ + 1)) :=
  Finset.univ.filter (fun k => historyParentLevel t u e k ≤ s₀)

theorem mem_historyParentCounts (u : t.Port) (e : ℕ) (k : Fin (s₀ + 1)) :
    k ∈ historyParentCounts t u e ↔ historyParentLevel t u e k ≤ s₀ := by
  simp [historyParentCounts]

/-- Transport the rows of the actual prefix matrix to a given level. -/
def historyPrefixAtLevel (z : Draw t) (π : Path t) (m : ℕ) {e : ℕ}
    (he : prior t π m = e) : Matrix (Fin (D d R e)) (Fin (D d R s₀)) ℂ :=
  (prefixMatrix t z π m).submatrix (fun b => b.cast (congrArg (D d R) he.symm)) id

private theorem historyPrefixAtLevel_succ (hR : 0 < R) (z : Draw t) (π : Path t) (u : t.Port)
    {s e : ℕ} (hs : prior t π u.val = s) (he : s - (π u).val * t.freq u = e)
    (hend : prior t π (u.val + 1) = e) :
    historyPrefixAtLevel t z π (u.val + 1) hend =
      vacuumContactMatrixAtEnd t u z (π u).val he * mixer t u z s *
        historyPrefixAtLevel t z π u.val hs := by
  subst s
  ext b a
  exact congrFun (congrFun (prefixMatrix_succ t hR z π u)
    (b.cast (congrArg (D d R) he.symm))) a

/-- A path contributes its propagated matrix when it reaches the selected level. -/
def selectedHistoryTerm (z : Draw t) (π : Path t) (m e : ℕ)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) : Matrix (Fin (D d R e)) (Fin (D d R e)) ℂ :=
  if he : prior t π m = e then
    let A := historyPrefixAtLevel t z π m he
    A * X * Aᴴ
  else 0

/-- The fixed finite selection of full paths, propagated to depth `m` and
restricted to the declared level `e`. Each input matrix may depend on the path. -/
def selectedHistoryMatrix (z : Draw t) (S : Finset (Path t)) (m e : ℕ)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    Matrix (Fin (D d R e)) (Fin (D d R e)) ℂ :=
  ∑ π ∈ S, selectedHistoryTerm t z π m e (X π)

/-- At the port preceding `e`, collect exactly the chosen paths using `k`
whose current level is the reconstructed parent. -/
def selectedHistoryParentMatrix (z : Draw t) (S : Finset (Path t)) (u : t.Port) (e : ℕ)
    (k : Fin (s₀ + 1)) (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    Matrix (Fin (D d R (historyParentLevel t u e k)))
      (Fin (D d R (historyParentLevel t u e k))) ℂ :=
  selectedHistoryMatrix t z (S.filter fun π => π u = k) u.val (historyParentLevel t u e k) X

/-- The actual selected history sum at a positive end is the sum of the
canonical children of its eligible parents, grouped by the last occupation. -/
theorem selectedHistoryMatrix_succ (hR : 0 < R) (z : Draw t) (S : Finset (Path t))
    (u : t.Port) {e : ℕ} (he : 0 < e)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    selectedHistoryMatrix t z S (u.val + 1) e X =
      ∑ k ∈ historyParentCounts t u e,
        vacuumContactChildAtEnd t u z k.val (historyParentLevel_sub t u e k)
          (selectedHistoryParentMatrix t z S u e k X) := by
  calc
    _ = ∑ π ∈ S, ∑ k ∈ historyParentCounts t u e,
        if π u = k then vacuumContactChildAtEnd t u z k.val (historyParentLevel_sub t u e k)
          (selectedHistoryTerm t z π u.val (historyParentLevel t u e k) (X π)) else 0 := by
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hend : prior t π (u.val + 1) = e
      · have hp := prior_eq_historyParentLevel t π u he hend
        have hmem : π u ∈ historyParentCounts t u e :=
          (mem_historyParentCounts t u e _).mpr (hp ▸ Nat.sub_le _ _)
        rw [Finset.sum_eq_single (π u)]
        · simp only [ite_true, selectedHistoryTerm, dite_eq_left hend, dite_eq_left hp]
          rw [historyPrefixAtLevel_succ t hR z π u hp (historyParentLevel_sub t u e _) hend]
          simp only [vacuumContactChildAtEnd, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        · intro k _ hk
          exact ite_eq_right hk.symm
        · exact fun hn => (hn hmem).elim
      · simp only [selectedHistoryTerm, dite_eq_right hend]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        by_cases hk : π u = k
        · have hp : prior t π u.val ≠ historyParentLevel t u e k := by
            intro hs
            apply hend
            rw [prior_succ, hs, hk, historyParentLevel_sub]
          simp [hk, hp, vacuumContactChildAtEnd]
        · simp [hk]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [selectedHistoryParentMatrix, selectedHistoryMatrix, vacuumContactChildAtEnd,
        Matrix.mul_sum, Matrix.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs <;> simp

/-- The selected sum depends only on the draw at strictly earlier ports. -/
theorem selectedHistoryMatrix_draw_congr {z z' : Draw t} (S : Finset (Path t)) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (e : ℕ)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hz : ∀ j : t.Port, j.val < m → z j = z' j) :
    selectedHistoryMatrix t z S m e X = selectedHistoryMatrix t z' S m e X := by
  refine Finset.sum_congr rfl fun π _ => ?_
  have hprefix : prefixMatrix t z π m = prefixMatrix t z' π m := by
    ext b a
    exact congrFun (pathVector_congr t (fun i => if i = a.val then 1 else 0) hm hz
      (fun _ _ => rfl)) b.val
  simp only [selectedHistoryTerm, historyPrefixAtLevel, hprefix]

/-- The parent sums are fixed before the full current setting is chosen.
This applies in particular when only its chirp component is replaced. -/
theorem selectedHistoryParentMatrix_update (z : Draw t) (S : Finset (Path t))
    (u : t.Port) (e : ℕ) (k : Fin (s₀ + 1))
    (a : (Fin 3 → Fin 4 → Fin t.modulus) × Fin (s₀ + 1))
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    selectedHistoryParentMatrix t (Function.update z u a) S u e k X =
      selectedHistoryParentMatrix t z S u e k X := by
  apply selectedHistoryMatrix_draw_congr t _ u.isLt.le
  intro j hj
  exact Function.update_of_ne (ne_of_lt (show j < u from hj)) _ _

end QG.Scalar.Records
