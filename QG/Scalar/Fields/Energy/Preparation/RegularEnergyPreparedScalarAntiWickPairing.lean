import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairLeak

/-! The two spatial columns paired through a common bounded Fock middle. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open private regularPairScalarColumn_ae from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairLeak

variable {H : Hilbert}

abbrev RegularSpatialColumn (H : Hilbert) := Lp H.E 2 (volume : Measure Space3)

/-- Pair the two original spatial analysis columns, allowing distinct probe
pairs in the left and right slots. -/
def regularSpatialPairOperator (M : Op H)
    (A B : H.E →L[ℂ] RegularSpatialColumn H) : Op H :=
  A.adjoint.comp ((M.compLpL 2 volume).comp B)

/-- The two columns retain the spatial Lebesgue pairing, with the middle
acting on the Fock fibre. -/
theorem regularSpatialPairOperator_entry (M : Op H)
    (A B : H.E →L[ℂ] RegularSpatialColumn H) (u v : H.E) :
    ⟪u, regularSpatialPairOperator M A B v⟫_ℂ =
      ∫ y : Space3, ⟪A u y, M (B v y)⟫_ℂ := by
  change ⟪u, A.adjoint (M.compLpL 2 volume (B v))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.coeFn_compLpL (B v)] with y hy
  rw [hy]

private theorem regularSpatialPair_inner (M : Op H) (a b : RegularSpatialColumn H) :
    ⟪a, M.compLpL 2 volume b⟫_ℂ = ∫ y : Space3, ⟪a y, M (b y)⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.coeFn_compLpL b] with y hy
  rw [hy]

/-- Both scalar profiles remain inside the same spatial integral. The
Fock matrix entry is constant in the spatial variable. -/
theorem regularSpatialPair_scalar (M : Op H) (u v : H.E)
    (a b : Lp ℂ 2 (volume : Measure Space3)) :
    ⟪regularPairScalarColumn a u, M.compLpL 2 volume (regularPairScalarColumn b v)⟫_ℂ =
      (∫ y : Space3, conj (a y) * b y) * ⟪u, M v⟫_ℂ := by
  rw [regularSpatialPair_inner, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [regularPairScalarColumn_ae a u, regularPairScalarColumn_ae b v] with y hy hz
  rw [hy, hz, map_smul, inner_smul_left, inner_smul_right]
  ring

/-- Estimate both mixed terms and the error-error term after replacing
each spatial column by its scalar profile. -/
theorem regularSpatialPair_error (M : Op H)
    (a b a₀ b₀ : RegularSpatialColumn H) {ε₁ ε₂ : ℝ}
    (ha : ‖a - a₀‖ ≤ ε₁) (hb : ‖b - b₀‖ ≤ ε₂) :
    ‖(∫ y : Space3, ⟪a y, M (b y)⟫_ℂ) -
        ⟪a₀, M.compLpL 2 volume b₀⟫_ℂ‖ ≤
      ‖M‖ * (ε₁ * ‖b₀‖ + ‖a₀‖ * ε₂ + ε₁ * ε₂) := by
  let N := M.compLpL 2 (volume : Measure Space3)
  have hn : ‖N‖ ≤ ‖M‖ := M.norm_compLpL_le
  have hpair (u v : RegularSpatialColumn H) :
      ‖⟪u, N v⟫_ℂ‖ ≤ ‖M‖ * (‖u‖ * ‖v‖) := by
    calc
      _ ≤ ‖u‖ * ‖N v‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖M‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (N.le_of_opNorm_le hn v) (norm_nonneg _)
      _ = _ := by ring
  have hExpr : ⟪a, N b⟫_ℂ - ⟪a₀, N b₀⟫_ℂ =
      ⟪a - a₀, N b₀⟫_ℂ + ⟪a₀, N (b - b₀)⟫_ℂ + ⟪a - a₀, N (b - b₀)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [← regularSpatialPair_inner, hExpr]
  calc
    _ ≤ ‖⟪a - a₀, N b₀⟫_ℂ‖ + ‖⟪a₀, N (b - b₀)⟫_ℂ‖ + ‖⟪a - a₀, N (b - b₀)⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖M‖ * (ε₁ * ‖b₀‖) + ‖M‖ * (‖a₀‖ * ε₂) + ‖M‖ * (ε₁ * ε₂) := by
      have hε₁ := (norm_nonneg _).trans ha
      have hε₂ := (norm_nonneg _).trans hb
      refine add_le_add (add_le_add ((hpair _ _).trans ?_) ((hpair _ _).trans ?_))
        ((hpair _ _).trans ?_) <;> gcongr
    _ = _ := by ring

end QG.Scalar.Fields
