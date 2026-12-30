import QG.Scalar.Geometry.Radial.Mesh.RadialMeshDerivativeMoments

/-! Higher fixed moments in the installed circle and spherical basis. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Laboratory
open private radialMeshProduct_hasSum_sq from QG.Scalar.Geometry.Radial.Mesh.RadialMeshDerivativeMoments

local instance physicalTraceComplementParsevalSolid : IsFiniteMeasure solid :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure Space3).toSphere)

variable {T : ℝ} [Fact (0 < T)]

/-- Once the order-`p` log derivative and the (p)-fold angular Laplacian
are supplied in the original product chart, Parseval prices the fixed
joint moment without a sum over cutoffs. -/
theorem radialMeshProduct_fixed_joint_moment (p : ℕ) (F D A : Lp ℂ 2 (radialMeshMeasure T))
    (hLog : ∀ i : RadialMeshIndex, (radialMeshProductBasis T).repr D i =
      (2 * Real.pi * Complex.I * (i.1 : ℂ) / T)^p * (radialMeshProductBasis T).repr F i)
    (hAng : ∀ i : RadialMeshIndex, (radialMeshProductBasis T).repr A i =
      ((i.2.1 : ℂ) * ((i.2.1 : ℂ) + 1))^p * (radialMeshProductBasis T).repr F i) :
    let M (i : RadialMeshIndex) :=
      (logAngularOrder Prod.fst (fun q : RadialMeshIndex => q.2.1) i : ℝ) ^ (2 * p) *
        ‖(radialMeshProductBasis T).repr F i‖ ^ 2
    Summable M ∧ ∑' i, M i ≤ (T / (2 * Real.pi)) ^ (2 * p) * ‖D‖^2 + ‖A‖^2 := by
  intro M
  let c := T / (2 * Real.pi)
  let d := (2 * Real.pi) / T
  let L (i : RadialMeshIndex) := c ^ (2 * p) * ‖(radialMeshProductBasis T).repr D i‖^2
  let H (i : RadialMeshIndex) := ‖(radialMeshProductBasis T).repr A i‖^2
  have hT : 0 < T := Fact.out
  have hc : c * d = 1 := by
    dsimp [c, d]
    field_simp [hT.ne', Real.pi_ne_zero]
  have hLogNorm (i : RadialMeshIndex) :
      ‖(2 * Real.pi * Complex.I * (i.1 : ℂ) / T : ℂ)‖ = d * (i.1.natAbs : ℝ) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hT.le,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num [d]
    ring
  have hL (i : RadialMeshIndex) :
      L i = (i.1.natAbs : ℝ) ^ (2 * p) * ‖(radialMeshProductBasis T).repr F i‖^2 := by
    change c ^ (2 * p) * ‖(radialMeshProductBasis T).repr D i‖^2 = _
    rw [hLog, norm_mul, norm_pow, hLogNorm, mul_pow, ← pow_mul, mul_comm p 2, mul_pow,
      ← mul_assoc, ← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
  have hH (i : RadialMeshIndex) :
      (i.2.1 : ℝ) ^ (2 * p) * ‖(radialMeshProductBasis T).repr F i‖^2 ≤ H i := by
    have hDegree : (i.2.1 : ℝ) ≤ ‖((i.2.1 : ℂ) * ((i.2.1 : ℂ) + 1))‖ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i.2.1])
    change _ ≤ ‖(radialMeshProductBasis T).repr A i‖^2
    rw [hAng, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm p 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hDegree _) (sq_nonneg _)
  have hSum := ((radialMeshProduct_hasSum_sq D).mul_left (c ^ (2 * p))).add
    (radialMeshProduct_hasSum_sq A)
  have hCompare (i : RadialMeshIndex) : M i ≤ L i + H i := by
    change ((max i.1.natAbs i.2.1 : ℕ) : ℝ)^(2 * p) * _ ≤ _
    rcases le_total i.1.natAbs i.2.1 with h | h
    · rw [max_eq_right h]
      exact (hH i).trans (le_add_of_nonneg_left (by rw [hL]; positivity))
    · rw [max_eq_left h, ← hL]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hM : Summable M :=
    hSum.summable.of_nonneg_of_le (fun i => by dsimp [M]; positivity) hCompare
  exact ⟨hM, (hM.tsum_le_tsum hCompare hSum.summable).trans_eq hSum.tsum_eq⟩

end QG.Scalar.Geometry
