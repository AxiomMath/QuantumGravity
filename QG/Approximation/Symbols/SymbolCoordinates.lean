import QG.Approximation.Symbols.Buffers
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Recovery of the continuous collected coefficients from the diagonal real tests. The function space of evaluations has the product topology. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {n d : ℕ}

theorem phase_ext {p q : PhasePoly n}
    (h : ∀ x : Phase n, eval (realPoint x) p = eval (realPoint x) q) : p = q := by
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  have he : realPoint (phasePart Complex.re z) = z := by
    funext i
    rw [realPoint_phasePart]
    obtain ⟨t,ht⟩ := hz i (Set.mem_univ i)
    rw [← ht,Complex.ofReal_re]
  rw [← he]
  exact h _

def testSymbol (n d : ℕ) :
    restrictTotalDegree (Variable n) ℂ d →ₗ[ℂ] (Phase n → ℂ) :=
  (LinearMap.pi fun x => (aeval (R := ℂ) (realPoint x)).toLinearMap).comp
    (restrictTotalDegree _ _ d).subtype

theorem testSymbol_apply (p : restrictTotalDegree (Variable n) ℂ d) (x : Phase n) :
    testSymbol n d p x = eval (realPoint x) p.val := by
  change aeval (R := ℂ) (realPoint x) p.val = _
  rw [aeval_eq_eval]

theorem testSymbol_injective : Function.Injective (testSymbol n d) := by
  intro p q h
  apply Subtype.ext
  apply phase_ext
  intro x
  rw [← testSymbol_apply,← testSymbol_apply,h]

theorem continuous_coeff {T : Type*} [TopologicalSpace T] {P : T → PhasePoly n}
    (hd : ∀ t, (P t).totalDegree ≤ d)
    (h : ∀ x, Continuous fun t => eval (realPoint x) (P t)) (m : Variable n →₀ ℕ) :
    Continuous fun t => (P t).coeff m := by
  let U := restrictTotalDegree (Variable n) ℂ d
  let A := LinearEquiv.ofInjective (testSymbol n d) testSymbol_injective
  let f (t : T) : U := ⟨P t,(mem_restrictTotalDegree _ _ _).mpr (hd t)⟩
  have hc : Continuous fun t => A (f t) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    change Continuous fun t => testSymbol n d (f t) x
    simp_rw [testSymbol_apply]
    exact h x
  let L := (lcoeff ℂ m).comp (U.subtype.comp A.symm.toLinearMap)
  have hl := L.continuous_of_finiteDimensional.comp hc
  change Continuous (fun t => lcoeff ℂ m (A.symm (A (f t))).val) at hl
  simp_rw [A.symm_apply_apply] at hl
  exact hl

theorem word_homogeneous (v : List (Variable n)) :
    ((v.map X).prod : PhasePoly n).IsHomogeneous v.length := by
  induction v with
  | nil => exact isHomogeneous_one ..
  | cons i v ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
    exact (isHomogeneous_X ℂ i).mul ih

theorem symbol_cons (a : ℝ × List (Variable n)) (p : SymbolPoly n) :
    symbol (a::p) = C (a.1 : ℂ) * (a.2.map X).prod + symbol p := rfl

theorem symbol_append (p q : SymbolPoly n) : symbol (p ++ q) = symbol p + symbol q := by
  simp [symbol]

theorem symbol_scale (r : ℝ) (p : SymbolPoly n) :
    symbol (scaleList r p) = (r:ℂ) • symbol p := by
  apply MvPolynomial.funext
  intro z
  rw [eval_symbol,scaleList_value,smul_eq_C_mul,map_mul,eval_C,eval_symbol]

theorem word_term (a : ℝ × List (Variable n)) :
    (C (a.1 : ℂ) * (a.2.map X).prod : PhasePoly n).IsHomogeneous a.2.length := by
  simpa only [zero_add] using (isHomogeneous_C _ (a.1 : ℂ)).mul (word_homogeneous a.2)

theorem HomogeneousList.symbol_homogeneous {p : SymbolPoly n} (h : HomogeneousList d p) :
    (symbol p).IsHomogeneous d := by
  induction p with
  | nil => exact isHomogeneous_zero ..
  | cons a p ih =>
    have ha := word_term a
    rw [h a (List.mem_cons_self)] at ha
    exact ha.add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem symbol_degree {p : SymbolPoly n} (h : ∀ a ∈ p, a.2.length ≤ d) :
    (symbol p).totalDegree ≤ d := by
  induction p with
  | nil => simp [symbol]
  | cons a p ih =>
    rw [symbol_cons]
    exact (totalDegree_add _ _).trans (max_le
      ((word_term a).totalDegree_le.trans (h a List.mem_cons_self))
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

end QG.Approximation
