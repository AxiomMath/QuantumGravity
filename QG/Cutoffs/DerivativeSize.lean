import QG.Cutoffs.Words

/-! The derivative expansion costs at most one extra letter per
derivative. Its coefficients depend only on the word, the list of
differentiations and ℏ. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel

variable {n : ℕ} {hbar : ℝ} {i : Fin n} {t : ℂ × Mixed n}

private theorem variationLength {w : Mixed n} {m : Mark n}
    (h : t ∈ variation hbar i w m) : t.2.length ≤ w.length + 2 := by
  cases m with
  | energy | dir => simp [variation] at h
  | heat j | gen j | disp j =>
    by_cases hj : j = i
    · simp only [variation,ite_eq_left hj,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp
    · simp [variation,hj] at h

private theorem firstLength {w : Mixed n} (h : t ∈ first hbar i w) :
    t.2.length ≤ w.length + 1 := by
  induction w generalizing t with
  | nil => simp [first] at h
  | cons m w ih =>
    rw [first,List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih hp)
    · exact variationLength h

theorem derivativeLength {w : Pattern n} {d : List (Fin n)}
    (h : t ∈ derivatives hbar w d) : t.2.length ≤ w.length + d.length := by
  induction d generalizing t with
  | nil =>
    rw [derivatives,List.mem_singleton] at h
    simp [h]
  | cons i d ih =>
    obtain ⟨p,hp,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact (firstLength hv).trans (Nat.succ_le_succ (ih hp))

def coefficientSum (L : Terms n) : ℝ := (L.map fun p => ‖p.1‖).sum

theorem sumTermsCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y : Mixed n → E) (L : Terms n) {ε : ℝ}
    (h : ∀ p ∈ L, dist (X p.2) (Y p.2) ≤ ε) :
    dist (L.map fun p => p.1 • X p.2).sum (L.map fun p => p.1 • Y p.2).sum ≤
      coefficientSum L * ε := by
  induction L with
  | nil => simp [coefficientSum]
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [show coefficientSum (p :: L) = ‖p.1‖ + coefficientSum L from rfl,add_mul]
    apply (dist_add_add_le _ _ _ _).trans
    rw [dist_smul₀]
    exact add_le_add (mul_le_mul_of_nonneg_left (h p List.mem_cons_self) (norm_nonneg _))
      (ih fun _ hp => h _ (List.mem_cons_of_mem _ hp))

end QG.Cutoffs
