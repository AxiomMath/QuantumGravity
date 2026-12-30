import QG.Scalar.Fields.Operators.MarkedFittedProbe

/-! Accumulating the signed Schrödinger error across successive kicks.
The incoming comparison at a kick is the preceding comparison endpoint.
The initial vector can also be an inserted column. -/

noncomputable section
open Set

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- One fitted flight, with an allowance for the change of frame at entry.
The interval includes both endpoints and may reduce to a single date. -/
def SignedSteps (w : Field x) (L : ℝ) (d : History) (u : ℕ → x.H.E)
    (p : ℕ → ℝ → x.H.E) (a : ℝ) : Prop :=
  ∀ i, ∀ hi : i < d.length,
    u (i + 1) = p i (waitTime d i) ∧
    ∃ (p' k : ℝ → x.H.E) (R : ℝ), 0 ≤ R ∧
      (∀ s ∈ uIcc 0 (waitTime d i), HasDerivAt (p i) (p' s) s ∧
        Graph x.D.energy.operator (p i s) (k s) ∧
        ‖p' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ R) ∧
      ‖w.W (L • dilate L (amplitude c.hbar d[i].1)) (u i) - p i 0‖ +
        |waitTime d i| * R ≤ a

private theorem kick_date (w : Field x) (L : ℝ) (d : History) {i : ℕ}
    (hi : i < d.length) (v : x.H.E) :
    run w L (atDate d i 0) v =
      w.W (L • dilate L (amplitude c.hbar d[i].1)) (run w L (d.take i) v) := by
  simp only [atDate, prefixAt, zero_div, List.take_one_drop_eq_of_lt_length hi, List.map_cons,
    List.map_nil, List.get_eq_getElem, zero_mul, run, List.foldl_append, List.foldl_cons,
    List.foldl_nil, LinearIsometryEquiv.trans_apply, mul_zero, marked_wait_zero]

variable {w : Field x} {L a : ℝ} {d : History} {u : ℕ → x.H.E} {p : ℕ → ℝ → x.H.E}

/-- The full prefix estimate only adds local errors, with no factor from
the size of an earlier displacement or the sign of any intervening wait. -/
theorem SignedSteps.prefix (hs : SignedSteps w L d u p a) {i : ℕ} (hi : i ≤ d.length) :
    ‖run w L (d.take i) (u 0) - u i‖ ≤ i * a := by
  induction i with
  | zero => simp [emptyRun]
  | succ i ih =>
    obtain ⟨he, p', k, R, _, hres, hcost⟩ := hs i hi
    have hprev := ih (Nat.le_of_succ_le hi)
    let K := w.W (L • dilate L (amplitude c.hbar d[i].1))
    let V := x.wait (L * waitTime d i)
    have hclose : run w L (d.take (i+1)) (u 0) =
        V (K (run w L (d.take i) (u 0))) := by
      rw [List.take_succ_eq_append_getElem hi]
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil,
        LinearIsometryEquiv.trans_apply, V, K, waitTime, List.getElem?_eq_getElem hi,
        Option.getD_some]
    have hprop : ‖V (p i 0) - p i (waitTime d i)‖ ≤ |waitTime d i| * R := by
      rw [norm_sub_rev]
      simpa only [sub_zero, V] using marked_wait_residual_bound x L 0 (waitTime d i)
        (fun s h => (hres s h).1) (fun s h => (hres s h).2.1)
        (fun s h => (hres s h).2.2)
    rw [hclose, he, Nat.cast_succ, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (K (u i))) _).trans (add_le_add ?_ ?_)
    · rwa [← V.map_sub, V.norm_map, ← K.map_sub, K.norm_map]
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (V (p i 0)) _).trans ?_
      rw [← V.map_sub, V.norm_map]
      exact (add_le_add le_rfl hprop).trans hcost

/-- At a mark the endpoint data use the true kicked vector. Only the
elapsed part of the final signed residual is charged. -/
theorem signedHistoryDefect (hs : SignedSteps w L d u p a) {i : ℕ}
    (hi : i < d.length) {t : ℝ} (ht : t ∈ uIcc 0 (waitTime d i)) :
    ∃ (p' k : ℝ → x.H.E) (R : ℝ),
      (∀ s ∈ uIcc 0 t, HasDerivAt (p i) (p' s) s ∧
        Graph x.D.energy.operator (p i s) (k s) ∧
        ‖p' s + (Complex.I * (L / c.hbar : ℝ)) • k s‖ ≤ R) ∧
      ‖run w L (atDate d i 0) (u 0) - p i 0‖ + |t| * R ≤ (i + 1 : ℕ) * a := by
  obtain ⟨_, p', k, R, hR, hres, hcost⟩ := hs i hi
  have ht' : |t| ≤ |waitTime d i| := by
    simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using
      Real.dist_le_of_mem_uIcc ht left_mem_uIcc
  refine ⟨p', k, R, fun s h => hres s (uIcc_subset_uIcc_left ht h), ?_⟩
  rw [kick_date w L d hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  let K := w.W (L • dilate L (amplitude c.hbar d[i].1))
  refine (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (K (u i)) _)
    (mul_le_mul_of_nonneg_right ht' hR)).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ hcost
  change ‖K _ - K _‖ ≤ _
  rw [← K.map_sub, K.norm_map]
  exact hs.prefix hi.le

end QG.Scalar.Dynamics.Einstein
