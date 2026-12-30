import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateWordSum

/-! Read the remaining oscillator word in its original order. -/

noncomputable section

open QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber

variable {n r : ℕ}

/-- Apply removals in the order in which they are summed. -/
def oneDateRemoveAssigned (is : List (Fin r)) (a : Fin r → Fin n)
    (f : SchwartzMap (Coord n) ℂ) : SchwartzMap (Coord n) ℂ :=
  (is.map a).foldl (fun g i => coordinateLowerSchwartz i g) f

theorem oneDateRemoveAssigned_depends (is : List (Fin r)) (a b : Fin r → Fin n)
    (f : SchwartzMap (Coord n) ℂ) (h : ∀ p ∈ is, a p = b p) :
    oneDateRemoveAssigned is a f = oneDateRemoveAssigned is b f := by
  unfold oneDateRemoveAssigned
  rw [List.map_congr_left h]

/-- In a given word, at most one position carries a momentum weight. -/
def oneDateSlotWeight (mark : Option (Fin r)) (w : Fin n → ℝ) (m : ℕ)
    (p : Fin r) (i : Fin n) : ℝ :=
  if some p = mark then (w i)^m else 1

theorem oneDateSlotWeight_sq_le (mark : Option (Fin r)) (w : Fin n → ℝ)
    (hw : ∀ i, 1 ≤ w i) (m : ℕ) (p : Fin r) (i : Fin n) :
    ENNReal.ofReal ((oneDateSlotWeight mark w m p i)^2) ≤ ENNReal.ofReal (((w i)^m)^2) := by
  unfold oneDateSlotWeight
  split_ifs
  · exact le_rfl
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ zero_le_one (one_le_pow₀ (hw i)) _)

/-- The positional sum reads exactly the number-weighted removal moment.
The fold order keeps the differentiated input fixed while jets are summed. -/
theorem oneDateWordSum_remove_eq (W : Fin r → Fin n → ℝ) (is : List (Fin r))
    (hn : is.Nodup) (a : Fin r → Fin n) (s : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    oneDateWordSum (fun p i => ENNReal.ofReal ((W p i)^2)) is a (fun b =>
      ENNReal.ofReal (‖coordL2 (oneDateSchwartzNumberPower s (oneDateRemoveAssigned is b f))‖^2)) =
      oneDateSchwartzRemovalWordsPowerSq s (is.map W) f := by
  induction is generalizing f a with
  | nil => rfl
  | cons p is ih =>
    simp only [oneDateWordSum, List.map_cons, oneDateSchwartzRemovalWordsPowerSq]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [← ih (List.nodup_cons.mp hn).2 (Function.update a p i) (coordinateLowerSchwartz i f)]
    apply oneDateWordSum_congr
    intro b hb
    have hp := (hb p (List.nodup_cons.mp hn).1).symm
    simpa only [oneDateRemoveAssigned, List.map_cons, List.foldl_cons, Function.update_self] using
      congrArg (fun k => ENNReal.ofReal
        (‖coordL2 (oneDateSchwartzNumberPower s
          (oneDateRemoveAssigned is b (coordinateLowerSchwartz k f)))‖^2))
        (hp.trans (Function.update_self p i a))

private theorem ordinarySlots (is : List (Fin r)) (mark : Option (Fin r)) (w : Fin n → ℝ)
    (m : ℕ) (h : ∀ p ∈ is, some p ≠ mark) :
    is.map (oneDateSlotWeight mark w m) = List.replicate is.length (fun _ => 1) := by
  induction is with
  | nil => rfl
  | cons p is ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    congr 1
    ext i
    simp [oneDateSlotWeight, h p List.mem_cons_self]

private theorem moment_mono (w : Fin n → ℝ) (hw : ∀ i, 1 ≤ w i)
    (f : SchwartzMap (Coord n) ℂ) {e q : ℕ} (he : e ≤ q) :
    oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^e) f ≤
      oneDateSchwartzOccupationMass (fun v => (1 + ∑ i, w i * (v i : ℝ))^q) f := by
  apply ENNReal.tsum_le_tsum
  intro v
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_right₀ (by
    have h : 0 ≤ ∑ i, w i * (v i : ℝ) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (zero_le_one.trans (hw i)) (Nat.cast_nonneg _))
    linarith) he

/-- The remaining word uses its count and, if the marked slot still
belongs to that word, at most one weighted occupation moment. -/
theorem oneDateWordSum_remove_le (mark : Option (Fin r)) (w : Fin n → ℝ)
    (hw : ∀ i, 1 ≤ w i) (m : ℕ) (hm : 0 < m) (is : List (Fin r))
    (hn : is.Nodup) (a : Fin r → Fin n) (s : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    oneDateWordSum (fun p i => ENNReal.ofReal ((oneDateSlotWeight mark w m p i)^2)) is a (fun b =>
      ENNReal.ofReal (‖coordL2 (oneDateSchwartzNumberPower s (oneDateRemoveAssigned is b f))‖^2)) ≤
      oneDateSchwartzOccupationMass (fun v =>
        (1 + ∑ i, w i * (v i : ℝ))^(2*s + 2*m + is.length)) f := by
  rw [oneDateWordSum_remove_eq _ _ hn]
  by_cases he : ∃ p ∈ is, some p = mark
  · obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨l, q, rfl⟩ := List.append_of_mem hp
    have hDisj := hn.disjoint
    have hLast := (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).1
    have hl := ordinarySlots l (some p) w m (fun i hi h => by
      cases Option.some.inj h
      exact hDisj hi List.mem_cons_self)
    have hq := ordinarySlots q (some p) w m (fun i hi h => by
      cases Option.some.inj h
      exact hLast hi)
    rw [List.map_append, List.map_cons, hl, hq]
    have hW : oneDateSlotWeight (some p) w m p = fun i => (w i)^m := by
      ext i
      simp [oneDateSlotWeight]
    rw [hW]
    refine (oneDateSchwartzRemovalWordsPower_marked_le s l.length q.length m hm w hw f).trans ?_
    exact moment_mono w hw f (by simp only [List.length_append, List.length_cons]; omega)
  · rw [ordinarySlots _ _ _ _ (fun p hp h => he ⟨p, hp, h⟩)]
    exact (oneDateSchwartzRemovalWordsPower_unweighted_le s is.length w hw f).trans
      (moment_mono w hw f (by omega))

end QG.Scalar.Laboratory
