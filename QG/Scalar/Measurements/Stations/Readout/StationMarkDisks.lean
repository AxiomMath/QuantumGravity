import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorMark

/-! Assemble the supplied displaced matrix units on distinct marked disks. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Canonical.MarkRead

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {L : ℝ} {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}

def stationMarkPatchUnion (patch : Fin 5 → Algebra x.H) (Q : Mask) : Algebra x.H :=
  ⋃ d ∈ Q, patch d

def markReplace (S : Mask) (a n : k.Ports → ℕ) : k.Ports → ℕ :=
  fun j => if j.2.2 ∈ S then a j else n j

def markMatches (S : Mask) (b n : k.Ports → ℕ) : Prop :=
  ∀ j, j.2.2 ∈ S → n j = b j

private theorem markReplace_insert (S : Mask) (d : Fin 5) (a n : k.Ports → ℕ) :
    markReplace S a (markReplace {d} a n) = markReplace (insert d S) a n := by
  funext j
  by_cases hs : j.2.2 ∈ S <;> by_cases hd : j.2.2 = d <;> simp [markReplace, hs, hd]

private theorem markMatches_insert (S : Mask) (d : Fin 5) (hd : d ∉ S)
    (a b n : k.Ports → ℕ) :
    markMatches (insert d S) b n ↔ markMatches {d} b n ∧ markMatches S b (markReplace {d} a n) := by
  have hunchanged (j : k.Ports) (hj : j.2.2 ∈ S) : markReplace {d} a n j = n j := by
    have he : j.2.2 ≠ d := fun h => hd (h ▸ hj)
    simp [markReplace, he]
  constructor
  · intro h
    refine ⟨fun j hj => h j (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hj))), ?_⟩
    intro j hj
    rw [hunchanged j hj]
    exact h j (Finset.mem_insert_of_mem hj)
  · rintro ⟨h₁,h₂⟩ j hj
    rcases Finset.mem_insert.mp hj with h | h
    · exact h₁ j (Finset.mem_singleton.mpr h)
    · simpa only [hunchanged j h] using h₂ j h

theorem stationMarkMatrix_exists (F : Frame w k L axis patch) (Q S : Mask) (hS : S ⊆ Q)
    (a b : k.Ports → ℕ) :
    ∃ X ∈ generated (stationMarkPatchUnion patch Q),
      ∀ n v, X (F.column n v) = if markMatches S b n then F.column (markReplace S a n) v else 0 := by
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨1, fun _ _ => Commute.one_left _, fun n v => ?_⟩
      have hr : markReplace ∅ a n = n := funext fun _ => ite_eq_right (Finset.notMem_empty _)
      simp [markMatches, hr]
  | @insert d S hd ih =>
      have hdQ : d ∈ Q := hS (Finset.mem_insert_self d S)
      obtain ⟨X,hX,hXact⟩ := ih (fun _ h => hS (Finset.mem_insert_of_mem h))
      obtain ⟨Y,hY,hYact⟩ := F.matrixUnits d (fun j => a j.val) (fun j => b j.val)
      have hYmem : Y ∈ stationMarkPatchUnion patch Q :=
        Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hdQ,hY⟩⟩
      have hYa (n : k.Ports → ℕ) (v : F.osc.rem.E) :
          Y (F.column n v) = if markMatches {d} b n then F.column (markReplace {d} a n) v else 0 := by
        have he : (∀ i : DiskPorts k d, n i.val = b i.val) ↔ markMatches {d} b n :=
          ⟨fun h j hj => h ⟨j,Finset.mem_singleton.mp hj⟩,
            fun h j => h j.val (Finset.mem_singleton.mpr j.property)⟩
        have hr : (fun j : k.Ports => if _ : j.2.2 = d then a j else n j) = markReplace {d} a n := by
          funext j
          simp [markReplace]
        simpa only [Frame.column, hr, ite_congr he.eq (fun _ => rfl) (fun _ => rfl)] using hYact n v
      refine ⟨X * Y, fun U hU => (hX U hU).mul_left (hU Y (Or.inl hYmem)).symm, ?_⟩
      intro n v
      rw [mul_apply_eq_comp, hYa, ite_congr (markMatches_insert S d hd a b n).eq
        (fun _ => rfl) (fun _ => rfl)]
      by_cases hn : markMatches {d} b n
      · rw [ite_eq_left hn, hXact, markReplace_insert]
        by_cases h : markMatches S b (markReplace {d} a n) <;> simp [hn,h]
      · rw [ite_eq_right hn, map_zero, ite_eq_right (fun h => hn h.1)]

end QG.Scalar.Measurements.Stations
