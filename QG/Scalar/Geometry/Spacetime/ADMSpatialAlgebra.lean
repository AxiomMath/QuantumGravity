import QG.Geometry.Constraints.Pressure

/-! Trace reversal of the spatial Hamilton equation after lowering both
indices of its metric derivative. -/

noncomputable section
open QG.ScalarModel QG.Geometry Matrix
open scoped Classical Matrix

namespace QG.Scalar.Geometry.ADM

def traceReverse3 (h B A : Mat3) : Mat3 :=
  A - ((B * A).trace / 2) • h

/-- Once the scalar ADM constraint is imposed, the trace-reversed force
supplies the spatial Ricci equation with its scalar dyad. -/
theorem spatialTraceReverse (h B K R H D : Mat3) (N γ b : ℝ)
    (hb : B * h = 1) (hC : (B * R).trace + ((B * K).trace)^2 - (B * (K * B * K)).trace =
      (γ / 2) * ((B * D).trace + b^2)) :
    let θ := (B * K).trace
    let q := (B * (K * B * K)).trace
    let A := N • R - H + ((B * H).trace - N * (B * R).trace / 2) • h +
      N • ((2 : ℝ) • (K * B * K) - (2 * θ) • K - ((q - θ^2) / 2) • h) +
      (N * γ) • ((((B * D).trace - b^2) / 4) • h - (1/2 : ℝ) • D)
    N • R - H + (2 * N) • (K * B * K) - (2 * N * θ) • K +
        (N * (θ^2 - q)) • h - traceReverse3 h B A =
      (N * γ / 2) • D := by
  dsimp only
  unfold traceReverse3
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, hb, smul_eq_mul]
  have h1 : (1 : Mat3).trace = 3 := by simp
  rw [h1]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (N * h i j / 4) * hC


/-- Reversing the normalized momentum rate gives the rate of the
covariant second fundamental form. The shift Lie derivative is already
subtracted in both rates. -/
theorem secondFormRate_of_normalizedMomentum (h B K S A : Mat3) (N : ℝ)
    (hb : B * h = 1) (hB : h * B = 1)
    (hS : S = K - (B * K).trace • h) :
    let θ := (B * K).trace
    let q := (B * (K * B * K)).trace
    let DS := (2 * N) • (K * B * S + S * B * K) - (N * θ) • S - A
    DS - (((B * DS).trace - (2 * N) * (B * (K * B * S)).trace) / 2) • h -
        (N * (B * S).trace) • K =
      (4 * N) • (K * B * K) - (3 * N * θ) • K + (N * (θ^2 - q)) • h -
        traceReverse3 h B A := by
  let θ := (B * K).trace
  let q := (B * (K * B * K)).trace
  let DS := (2 * N) • (K * B * S + S * B * K) - (N * θ) • S - A
  change DS - (((B * DS).trace - (2 * N) * (B * (K * B * S)).trace) / 2) • h -
        (N * (B * S).trace) • K = _
  have h₁ : (1 : Mat3).trace = 3 := by simp
  have hr : K * B * h = K := by rw [Matrix.mul_assoc, hb, Matrix.mul_one]
  have hl : h * B * K = K := by rw [hB, Matrix.one_mul]
  have he : DS = (4 * N) • (K * B * K) - (5 * N * θ) • K + (N * θ^2) • h - A := by
    simp only [DS, hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_add, smul_smul, hr, hl]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hDtr : (B * DS).trace = 4 * N * q - 2 * N * θ^2 - (B * A).trace := by
    rw [he]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hb, h₁]
    ring
  have hT : (B * S).trace = -2 * θ := by
    simp only [hS, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, hb, h₁]
    ring
  have hq : (B * (K * B * S)).trace = q - θ^2 := by
    simp only [hS, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, hr]
    ring
  rw [hDtr, hT, hq, he]
  unfold traceReverse3
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end QG.Scalar.Geometry.ADM
