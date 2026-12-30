import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Pi

/-! A finite array estimate when each summed index occurs in two factors. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

private def momentAssignments (d : ι) (s : Finset α) : Finset (α → ι) :=
  Finset.univ.filter fun x => ∀ a ∉ s, x a = d

private theorem mem_momentAssignments {d : ι} {s : Finset α} {x : α → ι} :
    x ∈ momentAssignments d s ↔ ∀ a ∉ s, x a = d := by
  simp [momentAssignments]

private theorem momentAssignments_empty (d : ι) :
    momentAssignments (α := α) d ∅ = {fun _ => d} := by
  ext x
  simp [mem_momentAssignments, funext_iff]

/-- Freeing one coordinate amounts to updating a function fixed at that
coordinate with each possible value. -/
private theorem momentSum_insert (d : ι) (s : Finset α) {i : α} (hi : i ∉ s)
    (g : (α → ι) → ℝ) :
    (∑ x ∈ momentAssignments d (insert i s), g x) =
      ∑ x ∈ momentAssignments d s, ∑ j : ι, g (Function.update x i j) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (Function.update x i d, x i))
    (fun p => Function.update p.1 i p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_product.mpr ⟨mem_momentAssignments.mpr ?_, Finset.mem_univ _⟩
    intro a ha
    by_cases hai : a = i
    · subst a
      exact Function.update_self i d x
    · change Function.update x i d a = d
      rw [Function.update_of_ne hai]
      exact mem_momentAssignments.mp hx a (by simp [hai, ha])
  · rintro ⟨x, j⟩ hp
    apply mem_momentAssignments.mpr
    intro a ha
    have hs := Finset.mem_product.mp hp
    rw [Function.update_of_ne (fun e => ha (Finset.mem_insert.mpr (Or.inl e)))]
    exact mem_momentAssignments.mp hs.1 a
      (fun h => ha (Finset.mem_insert.mpr (Or.inr h)))
  · intro x _
    rw [Function.update_idem, Function.update_eq_self]
  · rintro ⟨x, j⟩ hp
    have hd : x i = d := mem_momentAssignments.mp (Finset.mem_product.mp hp).1 i hi
    have hUpdate : Function.update x i d = x := Function.update_eq_self_iff.mpr hd.symm
    simp only [Function.update_idem, Function.update_self, hUpdate]
  · intro x _
    rw [Function.update_idem, Function.update_eq_self]

/-- In one coordinate, keep two factors for Cauchy–Schwarz and bound the
other factors by their pointwise bounds. -/
private theorem momentSum_one (active : Finset β) (u : β → ℝ) (v : β → ι → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a j, 0 ≤ v a j)
    (hConst : ∀ a ∉ active, ∀ j, v a j = u a)
    {b c : β} (hbc : b ≠ c) (hb : b ∈ active) (hc : c ∈ active) :
    (∑ j : ι, ∏ a, v a j) ≤
      ∏ a, if a ∈ active then Real.sqrt (∑ j : ι, (v a j)^2) else u a := by
  let w (a : β) := if a ∈ active then Real.sqrt (∑ j : ι, (v a j)^2) else u a
  let rest := ((Finset.univ : Finset β).erase b).erase c
  have hSplit (z : β → ℝ) : (∏ a, z a) = (z b * z c) * ∏ a ∈ rest, z a := by
    have hmem : c ∈ (Finset.univ : Finset β).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ z (Finset.mem_univ b), ← Finset.mul_prod_erase _ z hmem, mul_assoc]
  have hw (a : β) : 0 ≤ w a := by
    unfold w
    split
    · exact Real.sqrt_nonneg _
    · exact hu a
  have hPoint (a : β) (j : ι) : v a j ≤ w a := by
    by_cases ha : a ∈ active
    · rw [show w a = Real.sqrt (∑ k : ι, (v a k)^2) from ite_eq_left ha]
      apply Real.le_sqrt_of_sq_le
      exact Finset.single_le_sum (fun k _ => sq_nonneg (v a k)) (Finset.mem_univ j)
    · rw [show w a = u a from ite_eq_right ha, hConst a ha j]
  have hRest (j : ι) : (∏ a ∈ rest, v a j) ≤ ∏ a ∈ rest, w a :=
    Finset.prod_le_prod₀ (fun a _ => hv a j) (fun a _ => hPoint a j)
  have hCS : (∑ j : ι, v b j * v c j) ≤ w b * w c := by
    simpa only [w, hb, hc, ite_true] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (v b) (v c)
  calc
    _ ≤ ∑ j : ι, (v b j * v c j) * ∏ a ∈ rest, w a := by
      apply Finset.sum_le_sum
      intro j _
      rw [hSplit (fun a => v a j)]
      exact mul_le_mul_of_nonneg_left (hRest j) (mul_nonneg (hv b j) (hv c j))
    _ = (∑ j : ι, v b j * v c j) * ∏ a ∈ rest, w a := by rw [Finset.sum_mul]
    _ ≤ (w b * w c) * ∏ a ∈ rest, w a :=
      mul_le_mul_of_nonneg_right hCS (Finset.prod_nonneg fun a _ => hw a)
    _ = ∏ a, w a := (hSplit w).symm

private theorem momentCover_on (d : ι) (S : β → Finset α)
    (hc : ∀ a, ∃ b c, b ≠ c ∧ a ∈ S b ∧ a ∈ S c)
    (s : Finset α) (f : β → (α → ι) → ℝ) (hn : ∀ b x, 0 ≤ f b x)
    (hs : ∀ b x y, (∀ a ∈ S b, x a = y a) → f b x = f b y) :
    (∑ x ∈ momentAssignments d s, ∏ b, f b x) ≤
      ∏ b, Real.sqrt (∑ x ∈ momentAssignments d (s ∩ S b), (f b x)^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.empty_inter, momentAssignments_empty, Finset.sum_singleton,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (hn _ _), le_refl]
  | @insert i s hi ih =>
    let active := Finset.univ.filter fun b => i ∈ S b
    let g (b : β) (x : α → ι) := if b ∈ active then
      Real.sqrt (∑ j : ι, (f b (Function.update x i j))^2) else f b x
    have hActive (b : β) : b ∈ active ↔ i ∈ S b := by simp [active]
    have hg (b : β) (x : α → ι) : 0 ≤ g b x := by
      unfold g
      split
      · exact Real.sqrt_nonneg _
      · exact hn b x
    have hDep (b : β) (x y : α → ι) (hxy : ∀ a ∈ S b, x a = y a) : g b x = g b y := by
      unfold g
      split
      · apply congrArg Real.sqrt
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        apply hs
        intro a ha
        by_cases hai : a = i
        · subst a
          simp
        · simpa only [Function.update_of_ne hai] using hxy a ha
      · exact hs b x y hxy
    have hOne (x : α → ι) :
        (∑ j : ι, ∏ a, f a (Function.update x i j)) ≤ ∏ a, g a x := by
      obtain ⟨b, c, hbc, hb, hc⟩ := hc i
      refine momentSum_one active (fun a => f a x) (fun a j => f a (Function.update x i j))
        (fun a => hn a x) (fun a j => hn a _) ?_ hbc ((hActive b).mpr hb) ((hActive c).mpr hc)
      intro a ha j
      apply hs
      intro k hk
      have hki : k ≠ i := fun he => ha ((hActive a).mpr (he ▸ hk))
      exact Function.update_of_ne hki j x
    have hNorm (b : β) :
        (∑ x ∈ momentAssignments d (s ∩ S b), (g b x)^2) =
          ∑ x ∈ momentAssignments d (insert i s ∩ S b), (f b x)^2 := by
      by_cases hb : i ∈ S b
      · rw [Finset.insert_inter_of_mem hb,
          momentSum_insert d (s ∩ S b) (fun hi' => hi (Finset.mem_inter.mp hi').1)]
        apply Finset.sum_congr rfl
        intro x _
        simp only [g, (hActive b).mpr hb, ite_true]
        exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (f b (Function.update x i j)))
      · rw [Finset.insert_inter_of_notMem hb]
        apply Finset.sum_congr rfl
        intro x _
        have h := mt (hActive b).mp hb
        simp only [g, h, ite_false]
    rw [momentSum_insert d s hi]
    calc
      _ ≤ ∑ x ∈ momentAssignments d s, ∏ b, g b x := Finset.sum_le_sum fun x _ => hOne x
      _ ≤ ∏ b, Real.sqrt (∑ x ∈ momentAssignments d (s ∩ S b), (g b x)^2) := ih g hg hDep
      _ = _ := Finset.prod_congr rfl fun b _ => congrArg Real.sqrt (hNorm b)

/-- Each index must occur in at least two factors. The bound is the
product of the square-sum norms over the coordinates used by each factor. -/
theorem stationMomentCover (d : ι) (S : β → Finset α) (f : β → (α → ι) → ℝ)
    (hn : ∀ b x, 0 ≤ f b x)
    (hs : ∀ b x y, (∀ a ∈ S b, x a = y a) → f b x = f b y)
    (hc : ∀ a, ∃ b c, b ≠ c ∧ a ∈ S b ∧ a ∈ S c) :
    (∑ x : α → ι, ∏ b, f b x) ≤
      ∏ b, Real.sqrt (∑ x : α → ι with ∀ a ∉ S b, x a = d, (f b x)^2) := by
  simpa [momentAssignments] using momentCover_on d S hc Finset.univ f hn hs

end QG.Scalar.Measurements.Stations
