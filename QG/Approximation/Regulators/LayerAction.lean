import QG.Approximation.Regulators.LayerFit

/-! Recover the finite Weyl actions on the full core at completed and intermediate degrees, and the small presentations of each old layer. -/

noncomputable section
open Finset Filter MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b J D d k j : ℕ} {c : Constants} {C : Chart c} {β : Series} {P : WeightedAxes}
    {hn : 0 < g+s} {μ : ℝ} {A : PhasePoly (g+s)} {θ : Box a b} {e : ℕ → SymbolPoly (g+s)}

namespace LayerFit

variable (h : LayerFit P C β g s hn J D μ A θ e)
include h

theorem pair {i : ℕ} (hi : i ∈ Ioc (J/2) (D/2)) (hj : Even J) :
    PairBound c.quantum (coordinates (g+s)) i (pairError c.hbar e i) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have := Nat.two_mul_div_two_of_even hj
  exact divided_pair (by omega) (h.small _ (mem_Ioc.mpr (by omega)))
    (h.small _ (mem_Ioc.mpr (by omega)))

theorem small_old (hA : A = 0) (hd : d ∈ Ioc J D)
    (hp : ∀ d ∈ Ioc J D, ∀ v, AtWidth c g s hn d v →
      layerPrice c.quantum (coordinates (g+s)) d (withPadding μ d v) ≤ Cutoffs.dyadic d) :
    ∃ v : SymbolPoly (g+s), HomogeneousList d v ∧ symbol v = layerSymbol P C β g s d θ ∧
      layerPrice c.quantum (coordinates (g+s)) d v ≤ Cutoffs.dyadic d := by
  have he : Divided c.quantum (coordinates (g+s)) hn d (e d) := h.small d hd
  exact ⟨_,he.padded μ,by rw [h.layers _ hd,hA,map_zero,zero_add],hp d hd _ he⟩

theorem accumulate (H : PlaneBounds C (liftLinear (P.frameAt g s θ))) (hj : J ≤ d) (hd : d ≤ D) :
    jetSymbol P C β g s d θ =
      jetSymbol P C β g s J θ + (∑ i ∈ Ioc J d, homogeneousComponent i A) +
        ∑ i ∈ Ioc J d, symbol (withPadding μ i (e i)) := by
  induction d, hj using Nat.le_induction with
  | base => simp
  | succ d hj ih =>
    rw [jetSymbol_succ P C β _ θ H,ih (by omega),h.layers _ (mem_Ioc.mpr (by omega)),
      sum_Ioc_next _ hj,sum_Ioc_next _ hj]
    abel

theorem action (H : PlaneBounds C (liftLinear (P.frameAt g s θ)))
    (hj : Even J) (hd : Even d) (hJ : J ≤ d) (hD : d ≤ D) (ha : Above J A)
    (hdeg : A.totalDegree ≤ d) :
    polyQuant c.hbar (jetList C β (P.frameAt g s θ) d) =
      Reference.padded c.hbar (weyl c.hbar (jetSymbol P C β g s J θ + A))
        (J/2) (d/2) μ (pairError c.hbar e) := by
  rw [polyQuant_eq_weyl]
  change weyl c.hbar (jetSymbol P C β g s d θ) = _
  rw [h.accumulate H hJ hD,ha.complete hdeg,map_add,map_sum]
  have ht := padded_sum c.hbar μ e (weyl c.hbar (jetSymbol P C β g s J θ + A))
    (Nat.div_le_div_right hJ : J/2 ≤ d/2)
  simp_rw [polyQuant_eq_weyl,Nat.two_mul_div_two_of_even hj,Nat.two_mul_div_two_of_even hd] at ht
  exact ht

end LayerFit
end QG.Approximation
