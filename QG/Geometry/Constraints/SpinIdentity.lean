import QG.Geometry.Constraints.FluxCalc

/-! The densitized Witten identity with the scalar matter term written
as a real square. The flat metric has positive scalar curvature sign on
round spheres, and the spinorial boundary contribution has factor γ/4. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

private theorem spin_combination {γ v R : ℝ} (hg : 0 < γ) (hv : 0 < v)
    {S : Mat3} (hS : S.IsSymm) (πs : ℝ) (a : Axis → ℝ) (u : Spinor)
    (U : Axis → Spinor)
    (hr : R = dot3 S S - S.trace^2 / 2 + γ / 2 * ((πs / v)^2 + ∑ i, (a i)^2)) :
    v * (spinSquare U + R * (u ⬝ᵥ u) / 4) +
      γ / 2 * ((∑ i, πs / 2 * a i * spinPair u (pauli i) u) +
        2 * v / γ * ∑ i, ∑ j, S i j * spinPair (U i) (pauli j) u) =
      v * (spinSquare (deformSpin S u U) +
        γ / 8 * (matterSpin (πs / v) a u ⬝ᵥ matterSpin (πs / v) a u)) := by
  rw [hr, spinSquare_deformSpin _ hS, matterSpin_square]
  simp only [mul_assoc (πs / 2), ← Finset.mul_sum]
  field_simp
  ring

variable {c : Constants} {z : Label} {p : Potentials} {F e : Metric3} {ψ : SpinField}

theorem tensor_symm (c : Constants) (z : Label) (p : Potentials) (x : Space3) :
    (piTensor c z p x).IsSymm :=
  Matrix.ext fun i j => piTensor_symmetric c z p x j i

theorem wit_divergence (hc : Constraints c z p) (H : OrthoFrame (metric c z p) F e)
    (hv : ContDiff ℝ 1 (fun x => Real.sqrt (metric c z p x).det)) (hp : MatSmooth 1 (piTensor c z p))
    (hψ : SpinSmooth 2 ψ) (x : Space3) :
    let h := metric c z p
    let P := piTensor c z p
    let v := Real.sqrt (h x).det
    let U := witDerivative e (omega h F e) (frameStress c h P F) ψ x
    let m := matterSpin (z.2.2 x / v) (frameGradient e z.1.2 x) (ψ x)
    divergence (witCurrent c h F e P ψ) x = v * (spinSquare U + c.gamma / 8 * (m ⬝ᵥ m)) := by
  have hg := gravCurrent_smooth hv (H.frame.of_le (by decide : 1 ≤ 2)) H.smooth_omega hψ
  have hm : Current (momCurrent (piTensor c z p) F ψ) :=
    momCurrent_smooth hp (H.coframe.of_le (by decide)) (hψ.of_le (by decide))
  dsimp only [witCurrent, witDerivative]
  rw [hg.div_add (hm.scale _) x, div_scale,
    gravCurrent_divergence hv (H.frame.of_le (by decide)) H.smooth_omega H.skew hψ
      (H.parallel hv) x, H.scalar_curvature x,
    momCurrent_divergence c H hp (tensor_symm c z p) hψ x]
  simp only [momentum_frame hc H]
  exact spin_combination (gamma_pos c) (Real.sqrt_pos.mpr (H.det x))
    (stress_symm _ _ _ _ _ (tensor_symm c z p x)) _ _ _ _ (scalar_frame hc H x)

theorem spin_self_nonneg (u : Spinor) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem wit_nonneg (hc : Constraints c z p) (H : OrthoFrame (metric c z p) F e)
    (hv : ContDiff ℝ 1 (fun x => Real.sqrt (metric c z p x).det)) (hp : MatSmooth 1 (piTensor c z p))
    (hψ : SpinSmooth 2 ψ)
    (he : ∀ x, pauliSum (witDerivative e (omega (metric c z p) F e)
      (frameStress c (metric c z p) (piTensor c z p) F) ψ x) = 0) :
    0 ≤ divergence (witCurrent c (metric c z p) F e (piTensor c z p) ψ) := by
  intro x
  rw [wit_divergence hc H hv hp hψ, spinSquare, he, zero_dotProduct, sub_zero]
  exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg
    (Finset.sum_nonneg fun _ _ => spin_self_nonneg _)
    (mul_nonneg (div_nonneg (gamma_pos c).le (by norm_num)) (spin_self_nonneg _)))

end QG.Geometry
