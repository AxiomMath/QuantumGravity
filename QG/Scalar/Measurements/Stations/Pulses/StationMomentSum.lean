import QG.Scalar.Measurements.Stations.Pulses.StationMomentCover
import QG.Scalar.Measurements.Stations.Pulses.StationMomentPartition

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {β ι : Type} [Fintype β] [Fintype ι]

private theorem stationMomentSum_cover {α : Type} [Fintype α] (d : ι) (slot : β → Bool → α)
    (M : β → ι → ι → ℝ) (hM : ∀ b i j, 0 ≤ M b i j)
    (hc : ∀ a, ∃ b c, b ≠ c ∧ a ∈ ({slot b false, slot b true} : Finset α) ∧
      a ∈ ({slot c false, slot c true} : Finset α)) :
    (∑ z : α → ι, ∏ b, M b (z (slot b false)) (z (slot b true))) ≤
      ∏ b, Real.sqrt (∑ i, ∑ j, (M b i j)^2) := by
  let S (b : β) : Finset α := {slot b false, slot b true}
  let f (b : β) (z : α → ι) : ℝ := M b (z (slot b false)) (z (slot b true))
  have hs (b : β) (x y : α → ι) (h : ∀ a ∈ S b, x a = y a) : f b x = f b y := by
    have hfalse : x (slot b false) = y (slot b false) := h _ (by simp [S])
    have htrue : x (slot b true) = y (slot b true) := h _ (by simp [S])
    simp only [f, hfalse, htrue]
  have hf (b : β) (z : α → ι) : 0 ≤ f b z := hM b (z (slot b false)) (z (slot b true))
  have hcover := stationMomentCover (α := α) d S f hf hs hc
  refine hcover.trans ?_
  apply Finset.prod_le_prod₀
  · exact fun _ _ => Real.sqrt_nonneg _
  · intro b _
    exact Real.sqrt_le_sqrt (stationMomentTwoSlots d (slot b false) (slot b true) (M b))

/-- Bound the paired moment sum by a partition count and the product of square-sum norms. -/
theorem stationMomentSum (M : β → ι → ι → ℝ) (hM : ∀ b i j, 0 ≤ M b i j) :
    (∑ x : β × Bool → ι with stationMomentPaired x,
      ∏ b, M b (x (b,false)) (x (b,true))) ≤
      (Fintype.card (β × Bool → β × Bool) : ℝ) *
        ∏ b, Real.sqrt (∑ i, ∑ j, (M b i j)^2) := by
  have hnorm : 0 ≤ ∏ b, Real.sqrt (∑ i, ∑ j, (M b i j)^2) :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  by_cases hι : Nonempty ι
  · obtain ⟨d⟩ := hι
    refine stationMomentPartition (fun x => ∏ b, M b (x (b,false)) (x (b,true)))
      (fun x => Finset.prod_nonneg fun b _ => hM b (x (b,false)) (x (b,true))) hnorm ?_
    intro π hπ
    let slot (b : β) (t : Bool) : Set.range π := ⟨π (b,t), Set.mem_range_self (b,t)⟩
    let S (b : β) : Finset (Set.range π) := {slot b false, slot b true}
    have hc (a : Set.range π) : ∃ b c, b ≠ c ∧ a ∈ S b ∧ a ∈ S c := by
      obtain ⟨⟨b, t⟩, ha⟩ := a.property
      obtain ⟨c, u, hcb, hval⟩ := hπ b t
      have hb : slot b t = a := Subtype.ext ha
      have hc' : slot c u = a := Subtype.ext (hval.symm.trans ha)
      refine ⟨b, c, hcb.symm, ?_, ?_⟩
      · rw [← hb]
        cases t <;> simp [S]
      · rw [← hc']
        cases u <;> simp [S]
    have hcover := stationMomentSum_cover (α := Set.range π) d slot M hM (by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hc)
    -- The two finite enumerations of the function type give the same universal finset.
    convert hcover using 1
    exact Finset.sum_congr (congrArg (@Finset.univ (Set.range π → ι)) (Subsingleton.elim _ _))
      (fun _ _ => rfl)
  · by_cases hβ : Nonempty β
    · obtain ⟨b⟩ := hβ
      let _ : IsEmpty (β × Bool → ι) := ⟨fun x => hι ⟨x (b,false)⟩⟩
      rw [Finset.sum_of_isEmpty]
      exact mul_nonneg (Nat.cast_nonneg _) hnorm
    · let _ : IsEmpty β := ⟨fun b => hβ ⟨b⟩⟩
      let _ : IsEmpty (β × Bool) := ⟨fun a => isEmptyElim a.1⟩
      have hpaired (x : β × Bool → ι) : stationMomentPaired x := fun b _ => isEmptyElim b
      simp [hpaired]

end QG.Scalar.Measurements.Stations
