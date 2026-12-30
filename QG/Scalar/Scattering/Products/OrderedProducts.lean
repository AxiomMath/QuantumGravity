import QG.Scalar.Scattering.Products.OrderedEndExtension
import QG.Scalar.Scattering.Products.OrderedMark
import QG.Scalar.Scattering.Products.OrderedRaw

/-! Physical ordered mark products and their normalized vacuum division. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- The physical marks at the common finite cutoff give the ordered product
recursion and vacuum division, with the canonical normalization under `J`. -/
theorem exists_orderedProducts {c : Constants} {x : Realized c}
    (p : Packets x) (S : Sectors x.H) (T : Op x.H) (hF : x.F = S.fock c.hbar)
    {A : Shear c} (hT : OrderedVertex S A T) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (ho : x.J S.vac = x.o)
    {f : Factors x} {w : Field x} (z : Residues p f w)
    {n : ℕ} (j : Fin n → MarkKind) (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    ∃ a b : Finset (Fin n) → x.H.E,
      a ∅ = S.vac ∧
      (∀ A i, (∀ k ∈ A, i < k) →
        a (insert i A) = orderedMark p S T (2*n+6) (j i) (g i) (a A)) ∧
      (∀ A, a A ∈ orderedLow S (2*A.card)) ∧
      (∀ A, ∑ U ∈ A.powerset, ⟪S.vac, a U⟫_ℂ • b (A \ U) = a A) ∧
      (∀ A, b A ∈ orderedLow S (2*A.card)) ∧
      Divided z j g ((Real.sqrt (n.factorial : ℝ))⁻¹ • x.J (b Finset.univ)) := by
  let X (i : Fin n) := orderedMark p S T (2*n+6) (j i) (g i)
  have hGraph (i : Fin n) (k : ℕ) (hk : k < n) (v : x.H.E) (hv : v ∈ orderedLow S (2*k)) :
      X i v ∈ orderedLow S (2*k+2) ∧
        Graph (z.D (j i) (g i)) (x.J v) (x.J (X i v)) := by
    obtain ⟨hl, hgraph⟩ := orderedMark_graph p S T hF hT B hx w (j i) (hg i)
      (N := 2*n+6) (by omega) hv
    exact ⟨hl, (z.operator (j i) (g i) (hg i) _ _).mpr
      ((graph_markOperator w (j i) (g i) _ _).mp hgraph)⟩
  obtain ⟨a, b, hVac, hInsert, hRaw, hEval, hDivide, hLow⟩ :=
    exists_orderedRaw S x.J (fun i => z.D (j i) (g i)) X hGraph
  exact ⟨a, b, hVac, hInsert, hRaw, hDivide, hLow,
    orderedDivided z j g a b S.vac ho hEval hDivide⟩

end QG.Scalar.Scattering
