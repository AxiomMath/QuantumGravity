import QG.Geometry.Constraints.Taylor

/-! Polynomial witnesses at every finite level in the prescribed phase coordinates. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

variable {n g s d : ℕ} {c : Constants} {C : Chart c} {b : Series} {B : Resolution g s}

/-- Expand each power of the sum of squares by choosing one coordinate
in each slot. The two copies of a word supply the coordinate squares. -/
def radialList (n k : ℕ) (r : ℝ) : SymbolPoly n :=
  (Finset.univ : Finset (Fin k → Variable n)).toList.map fun a =>
    (r, List.ofFn a ++ List.ofFn a)

theorem radialList_value (r : ℝ) (k : ℕ) (z : Variable n → ℂ) :
    polynomialValue (radialList n k r) z = (r : ℂ) * (∑ i, z i ^ 2) ^ k := by
  have expand := Fintype.prod_sum (ι := Fin k) (κ := fun _ => Variable n)
    (fun _ i => z i ^ 2)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at expand
  rw [expand, Finset.mul_sum]
  simp only [polynomialValue, radialList, List.map_map, Finset.sum_map_toList,
    Function.comp_apply, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, pow_two, Finset.prod_mul_distrib]

theorem radialList_degree {a : ℝ × List (Variable n)} {r : ℝ} {k : ℕ}
    (ha : a ∈ radialList n k r) : a.2.length = 2 * k := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  simp [two_mul]

theorem realPoint_squares (x : Phase n) :
    ∑ i, (realPoint x i) ^ 2 = (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 : ℝ) := by
  rw [Fintype.sum_sum_type]
  simp [realPoint, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

def addWall (b : Series) (d : ℕ) (w : Wall) (p : SymbolPoly n) : SymbolPoly n :=
  p ++ radialList n (d/2 + 1) (w.val * b.wall d)

theorem addWall_spec (b : Series) (d : ℕ) (w : Wall) (p : SymbolPoly n) :
    WallAdded b d w p (addWall b d w p) := by
  intro x
  rw [addWall, polynomialValue_append, radialList_value, realPoint_squares,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]

theorem addWall_degree {p : SymbolPoly n} {w : Wall} (hd : Even d)
    {a : ℝ × List (Variable n)} (ha : a ∈ addWall b d w p) :
    a ∈ p ∨ a.2.length = d + 2 := by
  rcases List.mem_append.mp ha with h | h
  · exact Or.inl h
  · right
    rw [radialList_degree h, mul_add, Nat.two_mul_div_two_of_even hd, mul_one]

/-- Witnesses with actual word length bounds, including both endpoints
of the strength interval. The first list is independent of the wall. -/
theorem finite_symbols (h : AnalyticData C b B) (hd : Even d) :
    ∃ p : SymbolPoly (g+s), Jet C b B d p ∧ (∀ a ∈ p, a.2.length ≤ d) ∧
      ∀ w : Wall, ∃ q, WallAdded b d w p q ∧
        ∀ a ∈ q, a.2.length ≤ d ∨ a.2.length = d + 2 := by
  refine ⟨jetList C b B d, jetList_spec h d, fun _ ha => jetList_degree ha, ?_⟩
  intro w
  refine ⟨_, addWall_spec b d w _, ?_⟩
  intro a ha
  exact (addWall_degree hd ha).imp_left jetList_degree

/-- Specialization to the common plan, ready for the finite law. -/
theorem plan_symbols (p : Construction.Plan c) (a : Site) (d : ℕ) (w : Wall) :
    let t := jetList p.chart p.series (p.basis a) d
    Jet p.chart p.series (p.basis a) d t ∧ WallAdded p.series d w t (addWall p.series d w t) :=
  ⟨jetList_spec (p.analytic a) d, addWall_spec _ _ _ _⟩

end QG.Geometry
