import QG.Scalar.Scattering.Trees.Expansion.FastTreeTrace

/-! The chronological labels of each three-event trace determine a connected layout. -/

noncomputable section
namespace QG.Scalar.Scattering
open FastTreeLayout

private theorem ascending_pair {a b x y : Fin 7} (hab : a < b) (hxy : x < y)
    (h : ({a,b} : Finset (Fin 7)) = {x,y}) : x = a ∧ y = b := by
  have hx : x ∈ ({x,y} : Finset (Fin 7)) := Finset.mem_insert_self _ _
  have hy : y ∈ ({x,y} : Finset (Fin 7)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [← h, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (lt_irrefl _ hxy).elim
  · exact ⟨rfl, rfl⟩
  · exact ((not_lt_of_ge hab.le) hxy).elim
  · exact (lt_irrefl _ hxy).elim

private theorem empty_ne_pair (x y : Fin 7) : (∅ : Finset (Fin 7)) ≠ {x,y} := by
  intro h
  have hx : x ∈ ({x,y} : Finset (Fin 7)) := Finset.mem_insert_self _ _
  rw [← h] at hx
  exact Finset.notMem_empty x hx

private theorem realized_of_empty {A S H} (h : FastTreeTrace 7 A S H)
    (hempty : S = ∅) (hlen : H.length = 3) :
    FastTreeTrace.Realized A H := by
  cases h with
  | split h hd =>
    cases h with
    | split h hm =>
      cases h with
      | split h _ =>
        cases h
        simp at hlen
      | join h hxy hs =>
        cases h <;> try simp at hlen
        rename_i last middle x y
        -- The join leaves slot 2, and the first split replaces it with slots 3 and 4.
        obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (0 : Fin 7) < 1) hxy hs
        change middle ∈ ({2} : Finset (Fin 7)) at hm
        obtain rfl := Finset.mem_singleton.mp hm
        change last ∈ ({3,4} : Finset (Fin 7)) at hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · refine ⟨paired, ![2,3,0,1,6,4,5], paired_channel, ?_, ?_, ?_,
            ⟨0,1,2⟩, ⟨5,6,3⟩, ⟨3,4,2⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
        · refine ⟨paired, ![2,3,0,6,1,4,5], paired_channel, ?_, ?_, ?_,
            ⟨0,1,2⟩, ⟨5,6,4⟩, ⟨3,4,2⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
    | join h hxy hs =>
      cases h with
      | split h hf =>
        cases h <;> try simp at hlen
        rename_i last x y first
        -- The join uses both active scalars, leaving slots 3 and 4 for the last split.
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · change ({2,1} : Finset (Fin 7)) = {x,y} at hs
          rw [Finset.pair_comm 2 1] at hs
          obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (1 : Fin 7) < 2) hxy hs
          change last ∈ ({4,3} : Finset (Fin 7)) at hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · refine ⟨mixed false, ![2,6,0,3,1,4,5], mixed_channel false, ?_, ?_, ?_,
              ⟨2,3,0⟩, ⟨5,6,4⟩, ⟨1,2,4⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
          · refine ⟨mixed true, ![6,2,0,1,3,4,5], mixed_channel true, ?_, ?_, ?_,
              ⟨1,2,4⟩, ⟨5,6,3⟩, ⟨2,3,0⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
        · change ({2,0} : Finset (Fin 7)) = {x,y} at hs
          rw [Finset.pair_comm 2 0] at hs
          obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (0 : Fin 7) < 2) hxy hs
          change last ∈ ({4,3} : Finset (Fin 7)) at hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · refine ⟨mixed false, ![6,2,0,3,1,4,5], mixed_channel false, ?_, ?_, ?_,
              ⟨2,3,1⟩, ⟨5,6,4⟩, ⟨0,2,4⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
          · refine ⟨mixed true, ![2,6,0,1,3,4,5], mixed_channel true, ?_, ?_, ?_,
              ⟨0,2,4⟩, ⟨5,6,3⟩, ⟨2,3,1⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
      | join _ _ _ => exact (empty_ne_pair _ _ hs).elim
  | join h hxy hs =>
    cases h with
    | split h hm =>
      cases h with
      | split h hf =>
        cases h <;> try simp at hlen
        rename_i x y middle first
        -- The second split consumes a daughter or the remaining incident scalar.
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · change middle ∈ ({2,3,1} : Finset (Fin 7)) at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · change ({4,1} : Finset (Fin 7)) = {x,y} at hs
            rw [Finset.pair_comm 4 1] at hs
            obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (1 : Fin 7) < 4) hxy hs
            refine ⟨crossed true, ![4,2,1,5,0,6,3], crossed_channel true, ?_, ?_, ?_,
              ⟨1,4,6⟩, ⟨2,3,0⟩, ⟨4,5,2⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
          · change ({2,1} : Finset (Fin 7)) = {x,y} at hs
            rw [Finset.pair_comm 2 1] at hs
            obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (1 : Fin 7) < 2) hxy hs
            refine ⟨mixed true, ![6,2,0,1,4,5,3], mixed_channel true, ?_, ?_, ?_,
              ⟨1,2,6⟩, ⟨4,5,3⟩, ⟨2,3,0⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
          · change ({4,2} : Finset (Fin 7)) = {x,y} at hs
            rw [Finset.pair_comm 4 2] at hs
            obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (2 : Fin 7) < 4) hxy hs
            refine ⟨crossed false, ![2,4,0,3,1,5,6], crossed_channel false, ?_, ?_, ?_,
              ⟨2,3,0⟩, ⟨4,5,1⟩, ⟨2,4,6⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
        · change middle ∈ ({2,3,0} : Finset (Fin 7)) at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · change ({4,0} : Finset (Fin 7)) = {x,y} at hs
            rw [Finset.pair_comm 4 0] at hs
            obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (0 : Fin 7) < 4) hxy hs
            refine ⟨crossed true, ![2,4,1,5,0,6,3], crossed_channel true, ?_, ?_, ?_,
              ⟨0,4,6⟩, ⟨2,3,1⟩, ⟨4,5,2⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
          · change ({2,0} : Finset (Fin 7)) = {x,y} at hs
            rw [Finset.pair_comm 2 0] at hs
            obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (0 : Fin 7) < 2) hxy hs
            refine ⟨mixed true, ![2,6,0,1,4,5,3], mixed_channel true, ?_, ?_, ?_,
              ⟨0,2,6⟩, ⟨4,5,3⟩, ⟨2,3,1⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
          · change ({4,2} : Finset (Fin 7)) = {x,y} at hs
            rw [Finset.pair_comm 4 2] at hs
            obtain ⟨rfl, rfl⟩ := ascending_pair (by decide : (2 : Fin 7) < 4) hxy hs
            refine ⟨crossed false, ![4,2,0,3,1,5,6], crossed_channel false, ?_, ?_, ?_,
              ⟨2,3,1⟩, ⟨4,5,0⟩, ⟨2,4,6⟩, ?_, ?_, ?_, ?_⟩ <;> (try unfold FastTreeNode.Maps) <;> decide
      | join _ _ _ =>
        simp only [Finset.notMem_empty, ite_false] at hs
        exact (empty_ne_pair _ _ hs).elim
    | join _ _ _ => exact (empty_ne_pair _ _ hs).elim

/-- Three events with seven labels and no active scalars give a connected layout. -/
theorem FastTreeTrace.realized {A H} (h : FastTreeTrace 7 A ∅ H) (hlen : H.length = 3) :
    FastTreeTrace.Realized A H :=
  realized_of_empty h rfl hlen

end QG.Scalar.Scattering
