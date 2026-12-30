import QG.Canonical.BlackHoles.PortHistory
import QG.Scalar.BlackHoles.Records.Histories.ContactBlock

/-! Identification of the phased finite matrix in the installed emitted column. -/

noncomputable section
open scoped Classical BigOperators

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
  {s₀ : ℕ} {E : Base x d R} {f : Factors x} {rad : Radius} {p : Body.Calibration rad}
  {M : Body.Assignment f p} {C δ : ℝ} {G : Housing M d R s₀ C δ}
  {t : Schedule F d R s₀} {T : Ports E t} {H : HousingTensor G} {P : PortBank T}

/-- The same retained label placed at the level left by a block row. -/
def contactRowLevel (u : t.Port) {a r : ℕ} (ha : a ≤ s₀) (hr : r < D d R a)
    (k : Fin (stored d R a (t.freq u) r + 1)) : LevelIndex d R s₀ :=
  ⟨⟨a - t.freq u * k.val, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ha)⟩, ⟨r, by
    rw [Nat.mul_comm]
    exact ((contact_occupation_iff (contact_freq_pos t u) hr).mp
      (Nat.le_of_lt_succ k.isLt)).2⟩⟩

/-- The installed pulse bypasses the contact and outgoing phase if an
occupied column is unarmed or above the total-energy cap. -/
theorem jointColumn_emitted_of_inactive (u : t.Port) (z : Draw t)
    (b : JointColumn H P) (q : LevelIndex d R s₀) (hq : b.level = some q)
    (h : ¬ (b.armed ∧ q.1.val + t.freq u * b.number u 0 ≤ s₀)) :
    b.emitted u z = b.vector := by
  simp only [JointColumn.emitted, hq, ite_eq_right h]

/-- For a reached, armed, occupied column within the cap, the literal emitted
column is the finite phased matrix applied to its incoming occupation. -/
theorem jointColumn_emitted_eq_drivenContactBlock (u : t.Port) (z : Draw t)
    (b : JointColumn H P) (q : LevelIndex d R s₀) (hq : b.level = some q)
    (hb : b.armed = true) (ha : q.1.val + t.freq u * b.number u 0 ≤ s₀) :
    let a := q.1.val + t.freq u * b.number u 0
    let h := contact_input_occupation (m := b.number u 0) (contact_freq_pos t u) q.2.isLt
    let m : Fin (stored d R a (t.freq u) q.2.val + 1) := ⟨b.number u 0, Nat.lt_succ_of_le h.2⟩
    b.emitted u z = ∑ k, drivenContactBlock t u z a q.2.val k m •
      ({b with
        number := b.number.write u 0 k.val
        level := some (contactRowLevel u ha h.1 k)} : JointColumn H P).vector := by
  intro a h m
  let j := t.freq u
  let N := stored d R a j q.2.val
  have hN : N ≤ s₀ := (stored_le d R a j q.2.val).trans
    ((Nat.div_le_self _ _).trans ha)
  have hlevel : a - m.val * t.freq u = q.1.val := by
    change q.1.val + j * m.val - m.val * j = q.1.val
    rw [Nat.mul_comm j m.val, Nat.add_sub_cancel_right]
  rw [JointColumn.emitted, hq]
  simp only [hb, true_and, ite_eq_left ha]
  let term (k : ℕ) : E.kit.H.E :=
    let s := a - j*k
    if hs : s < s₀+1 then
      if hr : q.2.val < D d R s then
        (contact t u q.1.val q.2.val m.val k * QG.ScalarModel.BH.Driven.phase t u z k) •
          ({b with
            number := b.number.write u 0 k
            armed := true
            level := some ⟨⟨s, hs⟩, ⟨q.2.val, hr⟩⟩} : JointColumn H P).vector
      else 0
    else 0
  change (∑ k ∈ Finset.range (s₀+1), term k) = _
  have hsum : (∑ k ∈ Finset.range (N+1), term k) = ∑ k ∈ Finset.range (s₀+1), term k := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hN)) ?_
    intro k _ hk
    have hzero : contact t u q.1.val q.2.val m.val k = 0 := by
      by_contra hne
      apply hk
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      exact contactBlock_support t u h.1 h.2 (by rwa [hlevel])
    simp [term, hzero]
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (n := N+1) term]
  apply Finset.sum_congr rfl
  intro k _
  have hs : a - j * k.val < s₀+1 := (contactRowLevel u ha h.1 k).1.isLt
  have hr : q.2.val < D d R (a - j * k.val) := (contactRowLevel u ha h.1 k).2.isLt
  change term k.val = _
  have hcap : ¬s₀ < a := not_lt.mpr ha
  simp only [term, dite_eq_left hs, dite_eq_left hr, drivenContactBlock, ite_eq_right hcap,
    Matrix.of_apply, contactBlock, hlevel]
  rfl

end QG.Scalar.Records
