import QG.Construction.Convergence
import QG.ScalarModel.ScalarTests

/-! Array estimates for Theorem 16(i). The array estimates on x at its existing
registration. The operational meaning of a supplied design needs its own transfer theorem.
-/

open Filter
namespace QG.Construction
open ScalarModel

variable {c : Constants} {x : Realized c}

theorem installedOfLimits (h : ∀ bg bs, IsLimit (x.Q.cutoff.array bg bs actualLevel) x.C
    (fun i => (x.Q.embed (site i)).toLinearIsometry)) : installedArrays x := by
  intro bg bs
  let A := x.Q.cutoff.array bg bs actualLevel
  let J : Identifications A x.C := fun i => (x.Q.embed (site i)).toLinearIsometry
  have hl : IsLimit A x.C J := h bg bs
  refine ⟨finiteInputsOfProducts hl.products, ?_⟩
  intro n W K hK ε hε
  have every := eventually_all.mpr fun j => eventuallySmallMovingWordError hl.products
    (W j) hK x.o (fun i => (A.osc i).dyn.S.vacuum) hl.grounds ε hε
  filter_upwards [every] with i hi t ht mask j _
  exact (hi j t ht).le

/-- x and f are arbitrary. No clock or other application record is assumed. -/
theorem fixedFactors (x : Realized c) (f : Factors x) :
    (ScalarContinuum x ∧ installedArrays x ∧ Assigned x f) ↔
      FullFit x.Q.cutoff x.C x.Q.embed ∧ Assigned x f := by
  refine ⟨fun h => ⟨h.1.1, h.2.2⟩, ?_⟩
  rintro ⟨fit, h⟩
  exact ⟨scalarContinuumOfFit fit, installedOfLimits (fun bg bs => (fit.finite bg bs).2.1), h⟩

end QG.Construction
