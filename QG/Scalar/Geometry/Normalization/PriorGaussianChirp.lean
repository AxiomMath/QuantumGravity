import QG.Oscillator.Schrodinger

/-! Exact finite symplectic shear in the Lebesgue oscillator representation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel Oscillator

variable {n : ℕ}

/-- Quadratic phase multiplication realizes a lower symplectic shear. -/
def quadraticPhase (h : ℝ) (K : Coord n →L[ℝ] Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  modulation (fun x => ⟪K x,x⟫_ℝ / (2 * h)) (by fun_prop)

private theorem quadraticPhase_identity (h : ℝ) (K : Coord n →L[ℝ] Coord n)
    (hK : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ) (q p x : Coord n) :
    ⟪K x,x⟫_ℝ / (2 * h) + ⟪p, x - (2 : ℝ)⁻¹ • q⟫_ℝ / h =
    ⟪p + K q, x - (2 : ℝ)⁻¹ • q⟫_ℝ / h + ⟪K (x - q),x - q⟫_ℝ / (2 * h) := by
  simp only [map_sub, inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_right]
  rw [hK x q, real_inner_comm x (K q)]
  ring

/-- Conjugation shifts only the momentum coordinate, with the exact
Schrödinger half-translation phase and no scalar factor. -/
theorem quadraticPhase_weylCoord (h : ℝ) (K : Coord n →L[ℝ] Coord n)
    (hK : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ) (q p : Coord n) (v : Osc n) :
    quadraticPhase h K (weylCoord h q p v) =
      weylCoord h q (p + K q) (quadraticPhase h K v) := by
  let θ (x : Coord n) := ⟪K x,x⟫_ℝ / (2 * h)
  have hθ : Measurable θ := by fun_prop
  apply Lp.ext
  have ht := Filter.EventuallyEq.comp_tendsto (modulation_apply θ hθ v)
    (measurePreserving_sub_right volume q).quasiMeasurePreserving.tendsto_ae
  filter_upwards [modulation_apply θ hθ (weylCoord h q p v), weylCoord_apply h q p v,
    weylCoord_apply h q (p + K q) (quadraticPhase h K v), ht] with x hx hw hy hz
  change modulation θ hθ (weylCoord h q p v) x =
    weylCoord h q (p + K q) (modulation θ hθ v) x
  change weylCoord h q (p + K q) (modulation θ hθ v) x = _ at hy
  rw [hx, hw, hy]
  have hz' : modulation θ hθ v (x - q) = Complex.exp (Complex.I * (θ (x - q) : ℂ)) * v (x - q) :=
    hz
  change _ = _ * modulation θ hθ v (x - q)
  rw [hz', ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  rw [← mul_add, ← mul_add]
  simpa only [θ, Complex.ofReal_add, Complex.ofReal_div] using
    congrArg (fun r : ℝ => Complex.I * (r : ℂ)) (quadraticPhase_identity h K hK q p x)

end QG.Scalar.Geometry.PriorGaussian
