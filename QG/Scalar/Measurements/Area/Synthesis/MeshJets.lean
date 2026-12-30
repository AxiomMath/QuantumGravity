import QG.Scalar.Measurements.Area.Synthesis.MeshJetVertices

/-! Mixed differences from affine-quadratic jets in a mesh cell. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Type} [DecidableEq α]

/-- The scalar estimate for one choice of left factors and mixed pairs.
Use the true coefficients on supports without marked first legs. The
small jet budget applies only to supports meeting a marked first leg. -/
theorem AffineQuadratic.mixed_vertex_error (F : AffineQuadratic V) (z : V)
    (d : α → V) (J P : Finset (Finset α)) (legs : Finset α)
    (hJ : J = singletonPairSupports legs)
    (hP : P ⊆ J) (hCover : P.biUnion id = legs) (hDegree : coverDegree id P = legs.card)
    (ideal : Finset α → ℂ)
    (hFirst : ∀ s ∈ P, ∃ a ∈ s, ∀ s' ∈ J, s' ≠ s → a ∈ s' → ideal s' = 0)
    {δ B ε : ℝ} (hδ : 0 < δ) (hB : 1 ≤ B) (hStep : δ * B ≤ 1) (hε : 0 ≤ ε)
    (hCoeff : ∀ s ∈ J, ‖F.vertexCoeff z d δ s‖ ≤ B / 2)
    (hIdeal : ∀ s ∈ J, ‖ideal s‖ ≤ B)
    (hJet : ∀ s ∈ J, ‖F.vertexCoeff z d δ s - ideal s‖ ≤ ε) :
    ‖normalizedDifference δ legs (fun D => Complex.exp (F.value (z + ∑ i ∈ D, δ • d i))) -
      Complex.exp (F.value z) * ∏ s ∈ P, ideal s‖ ≤
      ‖Complex.exp (F.value z)‖ * (2 : ℝ)^J.card *
        ((legs.card : ℝ) * (ε + δ * B^2) * B^legs.card + δ * B^(legs.card+1)) := by
  have hEq : normalizedDifference δ legs
      (fun D => Complex.exp (F.value (z + ∑ i ∈ D, δ • d i))) =
      normalizedDifference δ legs (differenceVertex δ J id (F.value z) (F.vertexCoeff z d δ)) := by
    simp only [normalizedDifference_eq_sum]
    exact sum_congr rfl fun D hD => by
      rw [hJ, F.differenceVertex_eq z d δ (mem_powerset.mp hD)]
  rw [hEq]
  have hSupport : ∀ s ∈ J, s ⊆ legs := by
    intro s hs
    exact mem_powerset.mp ((mem_filter.mp (hJ ▸ hs)).1)
  have hNonempty : ∀ s ∈ J, 1 ≤ s.card := by
    intro s hs
    exact ((mem_filter.mp (hJ ▸ hs)).2).1
  exact normalizedDifference_ownPairs_error legs J P id hSupport hNonempty hP hCover hDegree
    (F.value z) (F.vertexCoeff z d δ) ideal hFirst hδ hB hStep hε hCoeff hIdeal hJet

/-- Marked singleton jets transport from the random centre to the mesh
cell. Unmarked singleton values can be kept as their true coefficients. -/
theorem AffineQuadratic.first_singleton_vertex_bound (F : AffineQuadratic V)
    (a z : V) (d : α → V) (i : α) {ρ δ Q ε : ℝ}
    (hDist : ‖z - a‖ ≤ ρ) (hd : ‖d i‖ ≤ 1) (hδ : 0 ≤ δ)
    (hQ : ‖F.hessian‖ ≤ Q) (hFirst : ‖F.slope a (d i)‖ ≤ ε) :
    ‖F.vertexCoeff z d δ {i}‖ ≤ ε + Q * ρ + δ * Q / 2 := by
  rw [F.vertexCoeff_singleton]
  have h := F.singleton_error a z (d i) hDist hd hδ hQ
  exact (norm_le_insert' (F.slope z (d i) + (δ : ℂ) * F.hessian (d i) (d i) / 2) (F.slope a (d i))).trans (by linarith only [h, hFirst])

/-- Removing the central exponential is stable under rounding within
the clipping box. -/
theorem AffineQuadratic.centre_exp_error (F : AffineQuadratic V) (a z : V)
    {ρ B Q E : ℝ} (hρ : 0 ≤ ρ) (hDist : ‖z - a‖ ≤ ρ)
    (hB : ‖F.slope a‖ ≤ B) (hQ : ‖F.hessian‖ ≤ Q)
    (hE : ‖F.value a‖ ≤ E) (hSmall : E + B * ρ + Q * ρ^2 / 2 ≤ 1) :
    ‖Complex.exp (F.value z) - 1‖ ≤ 2 * (E + B * ρ + Q * ρ^2 / 2) := by
  have hNorm : ‖F.value z‖ ≤ E + B * ρ + Q * ρ^2 / 2 := by
    have h := F.centre_error a z hρ hDist hB hQ
    exact (norm_le_insert' (F.value z) (F.value a)).trans (by linarith only [h, hE])
  exact (Complex.norm_exp_sub_one_le (hNorm.trans hSmall)).trans (by gcongr)

/-- Sum the bounded left factors against the mixed-difference errors,
with the ideal choice expansion retaining its common central factor. -/
theorem mesh_jet_choice_error {η : Type} [Fintype η]
    (F₀ : ℂ) (m raw ideal : η → ℂ) (E : η → ℝ)
    (h : ∀ j, ‖raw j - Complex.exp F₀ * ideal j‖ ≤ E j) :
    ‖(∑ j, m j * raw j) - Complex.exp F₀ * (∑ j, m j * ideal j)‖ ≤
      ∑ j, ‖m j‖ * E j := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show m j * raw j - Complex.exp F₀ * (m j * ideal j) =
    m j * (raw j - Complex.exp F₀ * ideal j) by ring, norm_mul]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

end QG.Scalar.Measurements.Area.Synthesis
