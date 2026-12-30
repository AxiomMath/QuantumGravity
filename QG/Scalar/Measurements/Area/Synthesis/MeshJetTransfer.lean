import QG.Scalar.Measurements.Area.Synthesis.MeshGrid

/-! The affine-quadratic exponent evaluated at the random centre and at
a deterministic centre in its mesh cell. -/

noncomputable section

open Finset

namespace QG.Scalar.Measurements.Area.Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A pointwise exponent in the real Weyl argument. The three coefficients
may depend on the Gaussian coordinates. -/
structure AffineQuadratic (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  constant : ℂ
  linear : V →L[ℝ] ℂ
  hessian : V →L[ℝ] V →L[ℝ] ℂ
  symmetric : ∀ u v, hessian u v = hessian v u

def AffineQuadratic.value (F : AffineQuadratic V) (a : V) : ℂ :=
  F.constant + F.linear a + F.hessian a a / 2

def AffineQuadratic.slope (F : AffineQuadratic V) (a : V) : V →L[ℝ] ℂ :=
  F.linear + F.hessian a

theorem AffineQuadratic.value_add (F : AffineQuadratic V) (a d : V) :
    F.value (a + d) = F.value a + F.slope a d + F.hessian d d / 2 := by
  simp only [value, slope, map_add, add_apply, F.symmetric d a]
  ring

theorem AffineQuadratic.slope_add (F : AffineQuadratic V) (a d v : V) :
    F.slope (a + d) v = F.slope a v + F.hessian d v := by
  simp [slope, add_assoc]

theorem AffineQuadratic.hessian_norm_le (F : AffineQuadratic V) (a d : V) :
    ‖F.hessian a d‖ ≤ ‖F.hessian‖ * ‖a‖ * ‖d‖ :=
  ((F.hessian a).le_opNorm d).trans <|
    mul_le_mul_of_nonneg_right (F.hessian.le_opNorm a) (norm_nonneg _)

theorem AffineQuadratic.centre_error (F : AffineQuadratic V) (a z : V)
    {ρ B Q : ℝ} (hρ : 0 ≤ ρ) (hDist : ‖z - a‖ ≤ ρ)
    (hB : ‖F.slope a‖ ≤ B) (hQ : ‖F.hessian‖ ≤ Q) :
    ‖F.value z - F.value a‖ ≤ B * ρ + Q * ρ^2 / 2 := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hB
  have hQ₀ : 0 ≤ Q := F.hessian.opNorm_nonneg.trans hQ
  rw [show z = a + (z - a) by abel, F.value_add,
    show F.value a + F.slope a (z - a) + F.hessian (z - a) (z - a) / 2 - F.value a =
      F.slope a (z - a) + F.hessian (z - a) (z - a) / 2 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, Complex.norm_ofNat]
  apply add_le_add
  · calc
      _ ≤ ‖F.slope a‖ * ‖z - a‖ := (F.slope a).le_opNorm _
      _ ≤ _ := by gcongr
  · have h := F.hessian_norm_le (z - a) (z - a)
    calc
      _ ≤ (‖F.hessian‖ * ‖z - a‖ * ‖z - a‖) / 2 := by gcongr
      _ ≤ (Q * ρ * ρ) / 2 := by gcongr
      _ = _ := by ring

/-- Moving the centre and including the diagonal term from a Boolean
vertex both preserve a small singleton when their respective steps
are small. -/
theorem AffineQuadratic.singleton_error (F : AffineQuadratic V) (a z v : V)
    {ρ δ Q : ℝ} (hDist : ‖z - a‖ ≤ ρ) (hv : ‖v‖ ≤ 1)
    (hδ : 0 ≤ δ) (hQ : ‖F.hessian‖ ≤ Q) :
    ‖(F.slope z v + (δ : ℂ) * F.hessian v v / 2) - F.slope a v‖ ≤
      Q * ρ + δ * Q / 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hDist
  have hQ₀ : 0 ≤ Q := F.hessian.opNorm_nonneg.trans hQ
  rw [show z = a + (z - a) by abel, F.slope_add,
    show F.slope a v + F.hessian (z - a) v + (δ : ℂ) * F.hessian v v / 2 - F.slope a v =
      F.hessian (z - a) v + (δ : ℂ) * F.hessian v v / 2 by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ,
    Complex.norm_ofNat]
  apply add_le_add
  · have hh := F.hessian_norm_le (z - a) v
    calc
      _ ≤ ‖F.hessian‖ * ‖z - a‖ * ‖v‖ := hh
      _ ≤ Q * ρ * 1 := by gcongr
      _ = _ := mul_one _
  · have hh := F.hessian_norm_le v v
    calc
      _ ≤ δ * (‖F.hessian‖ * ‖v‖ * ‖v‖) / 2 := by gcongr
      _ ≤ δ * (Q * 1 * 1) / 2 := by gcongr
      _ = _ := by rw [mul_one, mul_one]

/-- The mesh has the same error in the real parameter sup norm as in
each coordinate separately. -/
theorem meshCell_norm_error {ι Ω : Type*} [Fintype ι]
    {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {a : Ω → ι → ℝ}
    {j : ι → MeshCoordinate N} {y : Ω}
    (hy : y ∈ meshCell N ρ a j) (hCut : ∀ i, |a y i| ≤ ρ * N) :
    ‖meshPoint ρ j - a y‖ ≤ ρ := by
  rw [pi_norm_le_iff_of_nonneg hρ.le]
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using meshCell_error hρ hy i (hCut i)

end QG.Scalar.Measurements.Area.Synthesis
