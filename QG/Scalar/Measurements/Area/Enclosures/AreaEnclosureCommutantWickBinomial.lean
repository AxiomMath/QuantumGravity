import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWickInputs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype

/-! Binomial symmetrization of the retained coherent slots. -/

noncomputable section

open QG.ScalarModel QG.Boson

namespace QG.Scalar.Laboratory.Enlargement

private def leftSlots (n u : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.val < u

private theorem leftSlots_card {n u : ℕ} (h : u ≤ n) : (leftSlots n u).card = u := by
  classical
  have he : leftSlots n u = Finset.univ.map (Fin.castLEEmb h) := by
    ext i
    constructor
    · intro hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val,hi'⟩,Finset.mem_univ _,by ext; rfl⟩
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def mixedSlots {n : ℕ} (s : Finset (Fin n)) (a b : Amp) : Sector n :=
  productSector fun j => if j ∈ s then a else b

/-- On an unpaired split the cardinality-indexed term is the original
ordered product of the left and right groups. -/
theorem mixedSlots_append (u v : ℕ) (a b : Amp) :
    mixedSlots (leftSlots (u+v) u) a b =
      productSector (Fin.append (fun _ : Fin u => a) (fun _ : Fin v => b)) := by
  unfold mixedSlots
  congr 1
  funext j
  refine Fin.addCases (motive := fun j =>
    (if j ∈ leftSlots (u+v) u then a else b) =
      Fin.append (fun _ : Fin u => a) (fun _ : Fin v => b) j) ?_ ?_ j
  · intro i
    rw [Fin.append_left]
    apply ite_eq_left
    exact (Finset.mem_filter).mpr ⟨Finset.mem_univ _,i.isLt⟩
  · intro i
    rw [Fin.append_right]
    apply ite_eq_right
    intro hi
    exact (Nat.not_lt_of_ge (Nat.le_add_right u i.val)) (Finset.mem_filter.mp hi).2

private theorem symmetrize_mixedSlots_eq_of_card {n : ℕ} (s t : Finset (Fin n))
    (h : s.card = t.card) (a b : Amp) :
    symmetrize (mixedSlots s a b) = symmetrize (mixedSlots t a b) := by
  classical
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq s t h
  have hm (j : Fin n) : π j ∈ t ↔ j ∈ s := by
    rw [← hπ]
    simpa only [Equiv.symm_apply_apply] using
      (Finset.mem_map_equiv (f := π) (s := s) (b := π j))
  funext p σ
  unfold symmetrize
  congr 1
  trans ∑ τ : Equiv.Perm (Fin n),
    mixedSlots t a b (p ∘ ((τ * π⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n))
      (σ ∘ ((τ * π⁻¹ : Equiv.Perm (Fin n)) : Fin n → Fin n))
  · apply Finset.sum_congr rfl
    intro τ _
    rw [mixedSlots, mixedSlots, productSector, productSector]
    apply Fintype.prod_equiv π _ _
    intro j
    have hj : (τ * π⁻¹) (π j) = τ j := by
      change τ (π.symm (π j)) = τ j
      rw [Equiv.symm_apply_apply]
    simp only [hm, Function.comp_apply, hj]
  · exact Equiv.sum_comp (Equiv.mulRight π⁻¹) (fun τ : Equiv.Perm (Fin n) =>
      mixedSlots t a b (p ∘ τ) (σ ∘ τ))

private theorem pureSlots_add {n : ℕ} (a b : Amp) :
    productSector (fun _ : Fin n => a + b) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, mixedSlots s a b := by
  classical
  funext p σ
  simp only [productSector, mixedSlots, Pi.add_apply, Finset.sum_apply]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.prod_sdiff (Finset.mem_powerset.mp hs) (f := fun j =>
    (if j ∈ s then a else b) (p j) (σ j))]
  rw [mul_comm (∏ j ∈ s, a (p j) (σ j))]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp only [ite_eq_right (Finset.mem_sdiff.mp hj).2]
  · exact Finset.prod_congr rfl fun j hj => by simp only [ite_eq_left hj]

/-- The coefficient of the symmetrized term with exactly `u` retained
left slots is the ordinary binomial coefficient, including occupation zero. -/
theorem symmetrize_coherent_add (n : ℕ) (a b : Amp) :
    productSector (fun _ : Fin n => a + b) =
      ∑ u ∈ Finset.range (n + 1), (n.choose u : ℂ) •
        symmetrize (mixedSlots (leftSlots n u) a b) := by
  classical
  let f := productSector (fun _ : Fin n => a + b)
  have hsym : symmetrize f = f := by
    funext p σ
    unfold symmetrize
    have hp (π : Equiv.Perm (Fin n)) : f (p ∘ π) (σ ∘ π) = f p σ :=
      Equiv.prod_comp π (fun j => (a+b) (p j) (σ j))
    simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, div_eq_iff (by exact_mod_cast (Nat.factorial_pos n).ne' : (n.factorial : ℂ) ≠ 0)]
    exact mul_comm _ _
  have hsum : symmetrize f =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset, symmetrize (mixedSlots s a b) := by
    rw [show f = _ from pureSlots_add a b]
    funext p σ
    simp only [symmetrize, Finset.sum_apply]
    rw [Finset.sum_comm, Finset.sum_div]
  change f = _
  rw [← hsym, hsum]
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        symmetrize (mixedSlots (leftSlots n s.card) a b) := by
      apply Finset.sum_congr rfl
      intro s _
      apply symmetrize_mixedSlots_eq_of_card
      rw [leftSlots_card (by simpa using s.card_le_univ)]
    _ = _ := by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul ℂ]
        using Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n)))
          (fun u => symmetrize (mixedSlots (leftSlots n u) a b))

end QG.Scalar.Laboratory.Enlargement
