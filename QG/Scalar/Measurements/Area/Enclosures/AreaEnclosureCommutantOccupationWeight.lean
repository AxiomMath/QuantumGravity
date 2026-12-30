import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOccupation
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWeighted

/-! Number-resolved coherent action and its comparison with a supplied
closed Fock operator on the same carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

set_option maxHeartbeats 1000000

open private expOccupation_hasSum from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantOccupation

variable {K : Hilbert} {hbar : ℝ}

private abbrev Pair (K : Hilbert) := WithLp 2 (K.E × K.E)

private def coherentPairs (F : Fock K hbar) (A : PartialOp areaEnclosureScreenHilbert) :
    Submodule ℂ (Pair K) :=
  (Submodule.span ℂ {p | ∃ a b, Graph A a b ∧ p = WithLp.toLp 2 (screenExp F a,screenExp F b)}).topologicalClosure

private theorem coherentPairs_mem_iff (F : Fock K hbar) (A : PartialOp areaEnclosureScreenHilbert)
    (p : Pair K) : p ∈ coherentPairs F A ↔ p.ofLp ∈ coherentWeightGraph F A := by
  let U := WithLp.prodContinuousLinearEquiv 2 ℂ K.E K.E
  let T : Set (Pair K) := {p | ∃ a b, Graph A a b ∧ p = WithLp.toLp 2 (screenExp F a,screenExp F b)}
  let M := Submodule.span ℂ T
  have hSet : U '' T = {p | ∃ a b, Graph A a b ∧ p = (screenExp F a,screenExp F b)} := by
    ext p
    constructor
    · rintro ⟨_,⟨a,b,h,rfl⟩,rfl⟩
      exact ⟨a,b,h,rfl⟩
    · rintro ⟨a,b,h,rfl⟩
      exact ⟨WithLp.toLp 2 (screenExp F a,screenExp F b),⟨a,b,h,rfl⟩,rfl⟩
  have hSpan : U '' (M : Set (Pair K)) =
      Submodule.span ℂ {p | ∃ a b, Graph A a b ∧ p = (screenExp F a,screenExp F b)} := by
    change (U.toLinearMap : Pair K → K.E × K.E) '' (M : Set (Pair K)) = _
    rw [← Submodule.map_coe]
    change (↑(Submodule.map U.toLinearMap (Submodule.span ℂ T)) : Set (K.E × K.E)) = _
    rw [Submodule.map_span]
    exact congrArg (fun T : Set (K.E × K.E) => (Submodule.span ℂ T : Set (K.E × K.E))) hSet
  change p ∈ closure (M : Set (Pair K)) ↔ U.toHomeomorph p ∈ closure _
  rw [← hSpan]
  change p ∈ closure (M : Set (Pair K)) ↔ U.toHomeomorph p ∈ closure (U.toHomeomorph '' (M : Set (Pair K)))
  rw [← U.toHomeomorph.image_closure, U.toHomeomorph.injective.mem_set_image]

/-- Each physical (n)-particle coherent occupation lies in the
closed weighted graph with the occupation of the weighted label. -/
theorem coherentWeightGraph_occupation (F : Fock K hbar) (A : PartialOp areaEnclosureScreenHilbert)
    {a b : dialScreen} (h : Graph A a b) (n : ℕ) :
    (screenExpOccupation F n a,screenExpOccupation F n b) ∈ coherentWeightGraph F A := by
  let M := coherentPairs F A
  let p (j : ℕ) : Pair K := WithLp.toLp 2 (screenExpOccupation F j a,screenExpOccupation F j b)
  apply (coherentPairs_mem_iff F A (p n)).mp
  change p n ∈ M
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← M.orthogonal_orthogonal]
  refine (Mᗮ.mem_orthogonal' _).mpr fun w hw => ?_
  have hc (z : ℂ) : HasSum (fun j => ⟪w,p j⟫_ℂ * z^j) 0 := by
    let q : Pair K := WithLp.toLp 2 (screenExp F (z • a),screenExp F (z • b))
    have hq : q ∈ M := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨z • a,z • b,graphMem.mpr (A.graph.smul_mem z (graphMem.mp h)),rfl⟩)
    have hz : ⟪w,q⟫_ℂ = 0 := (M.mem_orthogonal' w).mp hw q hq
    have hs := (expOccupation_hasSum F w.fst a z).add (expOccupation_hasSum F w.snd b z)
    change HasSum _ ⟪w,q⟫_ℂ at hs
    rw [hz] at hs
    apply hs.congr_fun
    intro j
    change (⟪w.fst,screenExpOccupation F j a⟫_ℂ + ⟪w.snd,screenExpOccupation F j b⟫_ℂ) * z^j =
      z^j * ⟪w.fst,screenExpOccupation F j a⟫_ℂ + z^j * ⟪w.snd,screenExpOccupation F j b⟫_ℂ
    ring
  have hz := power_coeff_zero hc n
  rw [← inner_conj_symm, hz, map_zero]

/-- A closed Fock operator supplied on the coherent graph generators
agrees with every finite and closed weighted pair proved above. -/
theorem coherentWeightGraph_le_graph (F : Fock K hbar) (A : PartialOp areaEnclosureScreenHilbert)
    (G : PartialOp K) (hClosed : G.IsClosed)
    (hCoherent : ∀ a b : dialScreen, Graph A a b → Graph G (screenExp F a) (screenExp F b)) :
    coherentWeightGraph F A ⊆ (G.graph : Set (K.E × K.E)) := by
  apply closure_minimal _ hClosed
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,h,rfl⟩
  exact graphMem.mp (hCoherent a b h)

end QG.Scalar.Laboratory.Enlargement
