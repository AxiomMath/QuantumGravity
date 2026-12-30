import QG.Geometry.Hamiltonian.QuadraticVertex
import QG.Geometry.Hamiltonian.QuarticVertex
import QG.Geometry.Hamiltonian.NewtonVertex
import QG.Geometry.Hamiltonian.VectorVertex
import QG.Geometry.Hamiltonian.CurvatureSeries

/-! The protected polynomial on every real plane. Its values specify
the complex polynomial uniquely, including on non-coordinate planes. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c c' : Constants}

/-- The degree-two longitudinal field is ℒ applied to the bounded
inverse of div ℒ, with no factor of κ in its source. -/
theorem vertexW_inverse (C : Chart c) (z : Label) {s : ℕ} (hs : 5 ≤ s) :
    ∃ v : SobVector (s+1) 2, (∀ k, quadraticVector z k = ⇑(sobValue s 2 (v k))) ∧
      vertexW C z = longitudinalAt (fun i => ⇑(sobValue (s+2) 0 (vectorInv (s+1) v i))) := by
  obtain ⟨v, _, hv, hw, _⟩ := taylor_recursion C z 2 hs
  have h := (vector_vertex C z).symm.trans (vector_layer_eq C z 2)
  refine ⟨v.2, fun k => (congrFun h k).trans (hv k), ?_⟩
  rw [vertexW, ← hw]
  rfl

theorem vertex_fields_independent (C : Chart c) (C' : Chart c') (z : Label) :
    vertexU C z = vertexU C' z ∧ vertexW C z = vertexW C' z := by
  obtain ⟨v, hv, hw⟩ := vertexW_inverse C z le_rfl
  obtain ⟨v', hv', hw'⟩ := vertexW_inverse C' z le_rfl
  have he : v = v' := funext fun k =>
    sobValue_ext _ _ (congrFun ((hv k).symm.trans (hv' k)))
  refine ⟨funext fun x => (newton_vertex C z x).2.trans (newton_vertex C' z x).2.symm, ?_⟩
  rw [hw, he, hw']

def cubicEnergy (c : Constants) (z : Label) : ℝ :=
  ∫ x, cubicDensity c (curvCoeff 3) z x

def fourthForm (C : Chart c) (z : Label) : ℝ :=
  (∫ x, exchangeDensity C z x) + ∫ x, contactDensity z x

theorem fourthForm_independent (C : Chart c) (C' : Chart c') (z : Label) :
    fourthForm C z = fourthForm C' z := by
  obtain ⟨hu, hw⟩ := vertex_fields_independent C C' z
  simp only [fourthForm, exchangeDensity, hu, hw]

theorem energy_through_four (C : Chart c) (z : Label) :
    (∑ j ∈ Finset.range 5, rayCoeff j (fun t : ℝ => C.energy (t • z))) =
      freeEnergy z + cubicEnergy c z + c.kappa^2 * fourthForm C z := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    energy_ray_coeff C z (n := 0) (by decide), energy_ray_coeff C z (n := 1) (by decide),
    energy_ray_coeff C z (n := 2) (by decide), (cubic_vertex C z).2,
    (quartic_split C z).2.2]
  norm_num [cubicEnergy, fourthForm]

/-- One identity for all cutoffs at least four. The higher coefficients
of the earlier arities are retained in the total germ. -/
theorem protected_vertices (C : Chart c) (b : Series) {d : ℕ} (hd : 4 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] Label) (y : E) :
    (∑ j ∈ Finset.range 5, rayCoeff j (fun t : ℝ => b.germ C d (L (t • y)))) =
      freeEnergy (L y) + cubicEnergy c (L y) + c.kappa^2 * fourthForm C (L y) := by
  rw [← energy_through_four C]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have H := plane_bounds C L
  have he := H.protected_coeff b hj' (hj'.trans hd)
  unfold rayCoeff
  rw [iteratedDeriv_ray (H.restriction b d) y, he, ← iteratedDeriv_ray H.energy y]
  simp only [map_smul]

theorem jet_vertices_iff {g s : ℕ} {C : Chart c} {b : Series}
    {B : Resolution g s} {p : SymbolPoly (g+s)} :
    Jet C b B 4 p ↔ ∀ x, polynomialValue p (realPoint x) =
      ((freeEnergy (liftLabel B x) + cubicEnergy c (liftLabel B x) +
        c.kappa^2 * fourthForm C (liftLabel B x) : ℝ) : ℂ) := by
  apply forall_congr'
  intro x
  apply iff_of_eq
  exact congrArg (polynomialValue p (realPoint x) = ·)
    (congrArg Complex.ofReal (protected_vertices C b le_rfl (liftLinear B) x))

end QG.Geometry
