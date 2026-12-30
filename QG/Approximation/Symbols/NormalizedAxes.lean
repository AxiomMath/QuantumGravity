import QG.Approximation.Symbols.SlotChange
import QG.Approximation.Symbols.TableAction

/-! Transfer the full ordered interpolation property to the normalized shaped frames. Phase and species constraints are carried by the unshaped dual, independently of the shape box. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {n g s a b : ℕ} {D : Direction} {c : Constants} {H : MatrixOn g s} {p q : Modes}

theorem ChangeOfSlots.read (h : ChangeOfSlots p q H) (D : Direction) (θ : Box a b)
    (i : Slot g s) :
    ∑ j, H i j • Slot.read D (modeColumns g s p) θ j =
      Slot.read D (modeColumns g s q) θ i := by
  let L := D.action.change (boxParameters θ)
  have he := congrArg (L.prodCongr L) (h i)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

theorem ChangeOfSlots.flat (h : ChangeOfSlots p q H) (D : Direction) (c : Constants)
    (hn : 2 ≤ n) (a b : ℕ) (ν : Contraction n) :
    act H (leadingTable D c hn a b (modeColumns g s p) ν) =
      leadingTable D c hn a b (modeColumns g s q) ν := by
  ext y θ
  rw [act_apply,ContinuousMap.sum_apply]
  have he := (flatIntegral c ν hn).map_sum (α := fun _ => Slot g s)
    (fun i j => H (y i) j • Slot.read D (modeColumns g s p) θ j)
  simp only [h.read,ContinuousMultilinearMap.map_smul_univ] at he
  exact he.symm

theorem same_fields {z y : Grid n g s} (h : ∀ i, (z i).field = (y i).field)
    (hz : marked z) {f : C(Box a b,ℝ)} (hf : respects z f) :
    marked y ∧ respects y f := by
  obtain ⟨F,hF⟩ := hz
  have he (r : Bool) : present z r → present y r := by
    rintro ⟨i,hi⟩
    exact ⟨i,(congrArg scalarField (h i).symm).trans hi⟩
  exact ⟨⟨F,fun i => (hF i).trans (h i)⟩,fun θ η h₁ h₂ =>
    hf θ η (h₁ ∘ he false) (h₂ ∘ he true)⟩

theorem by_entries {M : Submodule ℝ (Table n g s a b)} (v : Table n g s a b)
    (h : ∀ z, datum z (v z) ∈ M) : v ∈ M := by
  have he : ∑ z, datum z (v z) = v := by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single y]
    · rw [datum_same]
    · exact fun z _ hz => datum_other (Ne.symm hz) _
    simp
  exact he ▸ M.sum_mem (fun z _ => h z)

theorem LeadingTests.normalized {w : Prices} (ht : LeadingTests D c w p)
    (ho : SplitOrtho q) (hs : ∀ g s, q.span g s = p.span g s) :
    LeadingTests D c w q := by
  intro n g s a b m hn z hz f hf
  choose H h using slot_expansion (hs g s)
  have hH : ChangeOfSlots p q H := h
  let K : MatrixOn g s := fun i j => dual q j (slotLabel p i)
  have hi : ∀ i j, ∑ k, H i k * K k j = if i = j then 1 else 0 := hH.inverse ho
  rw [← act_pair H K hi z f]
  apply affordable_map (act H) (hH.flat D c _ a b)
  refine by_entries _ (fun y => ?_)
  rw [act_datum,map_smul]
  by_cases h0 : ∏ i, K (y i) (z i) = 0
  · rw [h0,zero_smul]
    exact Submodule.zero_mem _
  have hfield i := dual_field p q (z i) (y i)
    (Finset.prod_ne_zero_iff.mp h0 i (Finset.mem_univ _))
  obtain ⟨hy,hf'⟩ := same_fields hfield hz hf
  exact Submodule.smul_mem _ _ (ht n g s a b m hn y hy f hf')

theorem weighted_interpolation (c : Constants) (w : Prices) :
    ∃ P : WeightedAxes, LeadingTests P.direction c w P.modes := by
  obtain ⟨p,P,hp,he⟩ := leading_lists c w
  exact ⟨P,hp.normalized P.split he⟩

end QG.Approximation
