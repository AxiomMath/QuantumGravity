import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingHierarchy
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTail

/-! Cancellation of the forcing terms in the grazing packet expansion. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial Finset
open scoped Matrix
open private grazingEquationEval grazingEquationEval_apply
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianEquation

set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem grazingTriangle {E : Type} [AddCommMonoid E] (k : ℕ) (f : ℕ → ℕ → E) :
    ∑ n ∈ range (k+1), ∑ i ∈ range n, f i (n-(i+1)) =
    ∑ i ∈ range k, ∑ j ∈ range (k+1), if i+1+j ≤ k then f i j else 0 := by
  calc
    _ = ∑ n ∈ range (k+1), ∑ i ∈ range k, if i < n then f i (n-(i+1)) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter]
      have h : (range k).filter (fun i => i < n) = range n := by
        ext i
        simp only [mem_filter, mem_range]
        have := mem_range.mp hn
        omega
      rw [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun n _ => n-(i+1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn
        simp only [mem_filter,mem_range] at hn ⊢
        omega
      · intro n hn m hm h
        simp only [mem_filter,mem_range] at hn hm
        omega
      · intro j hj
        refine ⟨i+1+j,?_,by omega⟩
        simp only [mem_filter,mem_range] at hj ⊢
        omega

variable {ι τ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [Fintype κ]

omit [DecidableEq ι] in
/-- Coefficient identity at arbitrary order, valid also at order zero
and at zero expansion parameter. -/
theorem pilotGrazingTruncation (Z : Matrix ι ι ℂ) (u v : ℕ → κ → List ι)
    (d : ℕ → κ → Matrix τ τ ℂ) (p : ℕ → τ → MvPolynomial ι ℂ) (k : ℕ) (ε : ℝ) (a : τ) :
    ∑ i ∈ range k, ∑ j ∈ range (k+1),
        (ε:ℂ)^(i+1+j) • pilotGrazingOperator Z (u i) (v i) (d i) (p j) a =
      (∑ n ∈ range (k+1), (ε:ℂ)^n • pilotGrazingForcing Z u v d p n a) +
        (ε:ℂ)^(k+1) • pilotGrazingTail Z u v d p k ε a := by
  let term (i j : ℕ) := (ε:ℂ)^(i+1+j) • pilotGrazingOperator Z (u i) (v i) (d i) (p j) a
  have hLow : (∑ n ∈ range (k+1), (ε:ℂ)^n • pilotGrazingForcing Z u v d p n a) =
      ∑ n ∈ range (k+1), ∑ i ∈ range n, term i (n-(i+1)) := by
    simp only [pilotGrazingForcing, Finset.smul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    simp only [term,show i+1+(n-(i+1)) = n by omega]
  rw [hLow, grazingTriangle, pilotGrazingTail, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i+1+j ≤ k
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), smul_zero, add_zero]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add, smul_smul, ← pow_add,
      show k+1+(i+1+j-(k+1)) = i+1+j by omega]

/-- The omitted term is the evaluation of the same bounded polynomial
as in the Gaussian decay estimate. The momentum words act first. -/
theorem pilotGrazingTruncation_eval (Z : Matrix ι ι ℂ) (hs : Zᵀ = Z)
    (u v : ℕ → κ → List ι) (d : ℕ → κ → Matrix τ τ ℂ)
    (p : ℕ → τ → MvPolynomial ι ℂ) (k : ℕ) (ε : ℝ) (a : τ) (x : ι → ℝ) :
    ∑ i ∈ range k, ∑ j ∈ range (k+1), (ε:ℂ)^(i+1+j) *
      ∑ l, ∑ b, d i l a b * ((u i l).map (fun h => (x h:ℂ))).prod *
        (v i l).foldr pilotGrazingMomentum (pilotGrazingEval Z (p j b)) x =
      (∑ n ∈ range (k+1), (ε:ℂ)^n * pilotGrazingEval Z (pilotGrazingForcing Z u v d p n a) x) +
        (ε:ℂ)^(k+1) * pilotGrazingEval Z (pilotGrazingTail Z u v d p k ε a) x := by
  have h := congrArg (grazingEquationEval Z x) (pilotGrazingTruncation Z u v d p k ε a)
  simpa only [map_sum,map_add,map_smul,smul_eq_mul,grazingEquationEval_apply,
    pilotGrazingOperator_eval Z hs] using h

end QG.Scalar.Measurements.Stations
