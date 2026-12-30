import QG.Geometry.Hamiltonian.RayVariation
import QG.Geometry.Hamiltonian.CubicVariation

/-! The quadratic Hamiltonian vector field of the protected cubic on the actual solved
germ, with the sign for σ. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

variable {c : Constants} (C : Chart c) (b : Series) {d : ℕ}

/-- The negative derivative against an arbitrary variation u has second
coefficient −σ(X_{E₃}(L v), L u). -/
theorem cubic_force {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 4 ≤ d) (L : E →ₗ[ℝ] Label) (u v : E) :
    rayCoeff 2 (forceRay (fun y => b.germ C d (L y)) u v) = -cubicPair c (L v) (L u) := by
  have he := (protected_cubic_variation C b hd L u v).unique (cubic_variation c (L v) (L u))
  exact neg_eq_iff_eq_neg.mp he

include C b in
/-- The force obtained by projecting the scalar stress agrees with the
full tensor component, including its normalization. -/
theorem cubic_scalar (f : Test) : cubicP c ((0, f), (0, 0)) = scalarForce c f := by
  have hp := (cubic_tt c ((0, f), (0, 0))).2
  apply Eq.symm
  refine (scalar_force_iff C b (d := 4) le_rfl f _).mpr ⟨hp, fun q => ?_⟩
  rw [cubic_force C b le_rfl]
  have hu : forcePlane q f (1, 0) = ((q, 0), (0, 0)) := by simp [forcePlane]
  have hv : forcePlane q f (0, 1) = ((0, f), (0, 0)) := by simp [forcePlane]
  rw [hu, hv]
  simp [cubicPair]

end QG.Geometry
