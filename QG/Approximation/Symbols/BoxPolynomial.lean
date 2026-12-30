import QG.Approximation.Symbols.ReadPhase
import QG.Approximation.Symbols.Reflection

/-! Continuous bounded-degree symbols with the two reflections and the correct restriction to each pure species. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {n g s a b : ℕ}

structure BoxPolynomial (g s : ℕ) (P : Box a b → PhasePoly (g+s)) : Prop where
  family : SymbolFamily P
  real : ∀ θ m, (((P θ).coeff m).re : ℂ) = (P θ).coeff m
  even : ∀ e θ, diagonalMap (signs g s e) (P θ) = P θ
  pure : ∀ q θ η, sameShape q θ η →
    diagonalMap (keep g s q) (P θ) = diagonalMap (keep g s q) (P η)

namespace BoxPolynomial

variable {P Q : Box a b → PhasePoly (g+s)}

theorem zero : BoxPolynomial (a := a) (b := b) g s (fun _ => 0) :=
  ⟨.const _,by simp,by simp,by simp⟩

theorem add (h : BoxPolynomial g s P) (h' : BoxPolynomial g s Q) :
    BoxPolynomial g s (fun θ => P θ + Q θ) :=
  ⟨h.family.add h'.family,by simp [h.real,h'.real],by simp [h.even,h'.even],
    fun q θ η hq => by rw [map_add,map_add,h.pure q _ _ hq,h'.pure q _ _ hq]⟩

theorem sub (h : BoxPolynomial g s P) (h' : BoxPolynomial g s Q) :
    BoxPolynomial g s (fun θ => P θ - Q θ) :=
  ⟨h.family.sub h'.family,by simp [h.real,h'.real],by simp [h.even,h'.even],
    fun q θ η hq => by rw [map_sub,map_sub,h.pure q _ _ hq,h'.pure q _ _ hq]⟩

theorem component (h : BoxPolynomial g s P) (n : ℕ) :
    BoxPolynomial g s (fun θ => homogeneousComponent n (P θ)) := by
  refine ⟨h.family.map _,?_,?_,?_⟩
  · intro θ m
    rw [coeff_homogeneousComponent]
    split
    · exact h.real _ _
    simp
  · intro e θ
    rw [diagonal_degree,h.even]
  intro q θ η hq
  rw [diagonal_degree,diagonal_degree,h.pure _ _ _ hq]

theorem coeff_same (h : BoxPolynomial g s P) {m : Variable (g+s) →₀ ℕ}
    {z : Grid n g s} (hz : letters z = m.toMultiset.toList) {q : Bool}
    (hp : ¬ present z (!q)) {θ η : Box a b} (ht : sameShape q θ η) :
    (P θ).coeff m = (P η).coeff m := by
  have he := congrArg (fun A : PhasePoly (g+s) => A.coeff m) (h.pure q θ η ht)
  simpa only [diagonal_coeff,← hz,grid_keep hp,mul_one] using he

theorem restriction (h : BoxPolynomial g s P) {m : Variable (g+s) →₀ ℕ}
    {z : Grid n g s} (hz : letters z = m.toMultiset.toList)
    (θ η : Box a b) (h₁ : present z false → θ.1 = η.1) (h₂ : present z true → θ.2 = η.2) :
    (P θ).coeff m = (P η).coeff m := by
  trans (P (η.1,θ.2)).coeff m
  · by_cases hg : present z false
    · rw [← h₁ hg]
    exact h.coeff_same hz (q := true) hg rfl
  by_cases hs : present z true
  · rw [h₂ hs]
  exact h.coeff_same hz (q := false) hs rfl

theorem grid_of_monomial (m : Variable (g+s) →₀ ℕ) (hm : m.degree = n) :
    ∃ z : Grid n g s, letters z = m.toMultiset.toList := by
  let l := m.toMultiset.toList
  have he : l.length = n := (Multiset.length_toList _).trans ((Finsupp.card_toMultiset m).trans hm)
  rw [← he]
  refine ⟨fun i => Slot.decode (l.get i),?_⟩
  simp only [letters,Slot.coord_decode,List.ofFn_get]
  rfl

theorem term (h : BoxPolynomial g s P) (hh : ∀ θ, (P θ).IsHomogeneous n)
    (m : Variable (g+s) →₀ ℕ) :
    Presentable (g := g) (s := s) n (fun θ => monomial m ((P θ).coeff m)) := by
  by_cases hm : ∀ θ, (P θ).coeff m = 0
  · simp only [hm,map_zero]
    exact .zero ..
  obtain ⟨θ,hθ⟩ := not_forall.mp hm
  have hd : m.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hh θ hθ
  obtain ⟨z,hz⟩ := grid_of_monomial m hd
  let f : C(Box a b,ℝ) := ⟨fun x => ((P x).coeff m).re,Complex.continuous_re.comp (h.family.coeff _)⟩
  have hf : respects z f := fun x y h₁ h₂ => congrArg Complex.re (h.restriction hz x y h₁ h₂)
  have hv := Presentable.single (marked_of_coeff (P θ) (fun e => h.even e θ) hθ hz) hf
  simp only [f,ContinuousMap.coe_mk,h.real,hz,product_letters,← monomial_eq] at hv
  exact hv

theorem presentable (h : BoxPolynomial g s P) (hh : ∀ θ, (P θ).IsHomogeneous n) :
    Presentable (g := g) (s := s) n P := by
  let t : Variable (g+s) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n
  let S := Finset.Icc 0 t
  have hs (θ) : (P θ).support ⊆ S := by
    intro m hm
    refine Finset.mem_Icc.mpr ⟨fun _ => Nat.zero_le _,fun i => ?_⟩
    change m i ≤ n
    exact (le_degreeOf_of_mem_support i hm).trans
      ((degreeOf_le_totalDegree _ i).trans (hh θ).totalDegree_le)
  have he : P = fun θ => ∑ m ∈ S, monomial m ((P θ).coeff m) := by
    funext θ
    exact (P θ).as_sum.trans (Finset.sum_subset (hs θ) (fun m _ hm => by
      rw [notMem_support_iff.mp hm,map_zero]))
  rw [he]
  exact Presentable.sum S (fun m _ => h.term hh m)

end BoxPolynomial
end QG.Approximation
