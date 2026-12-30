import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen

/-! The canonical polar screen contraction from the original matched rays. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private screenVariation screenAxis freeVariationTensor
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private freeVariationTensor_screen screen_inner_sum from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleProjectedScreen
open private project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private polarQuadrupole_tensorHarmonic_eq from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalPlane
open private quadrupoleMatrix quadrupoleMatrix_symm from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical

private theorem screenVariation_contract_of_supported (c : Constants) (I : Band) (z : Amp) (U : ℝ → Rays)
    (n : Angle) (r : ℝ) {S : Mat3} (hS : Sᵀ = S)
    (hPS : Project n.val * S = S) (hSP : S * Project n.val = S) :
    let p : Four := (2 * I.center - r,r • n.val)
    let J (m : Space3) := rayDisplacement U (m,r)
    dot3 (screenVariation c I z U n.val r) S =
      r^2 * dot3 (Matrix.of (freeMetricEntry c z p)) S +
        2 * r * ∑ i : Axis, ∑ b : Axis, S i b * (fderiv ℝ J n.val (screenAxis n.val i)).2 b := by
  intro p J
  have hn := mem_sphere_zero_iff_norm.mp n.property
  let P := Project n.val
  let B := Matrix.of (freeMetricEntry c z p)
  let W (i : Axis) := (fderiv ℝ J n.val (screenAxis n.val i)).2
  change dot3 _ S = r^2 * dot3 B S + 2*r*∑ i, ∑ b, S i b * W i b
  have hB : dot3 (P * B * P) S = dot3 B S := by
    rw [QG.Scalar.Barriers.dot3_eq_trace, QG.Scalar.Barriers.dot3_eq_trace, transpose_mul,
      transpose_mul, show Pᵀ = P from project_transpose n.val hn,
      Matrix.mul_assoc P (Bᵀ * P) S, Matrix.mul_assoc Bᵀ P S, show P * S = S from hPS,
      Matrix.trace_mul_comm P, Matrix.mul_assoc Bᵀ S P, show S * P = S from hSP]
  have hEq (i b : Axis) : screenVariation c I z U n.val r i b * S i b =
      r^2 * ((P * B * P) i b * S i b) +
      r * (S i b * ⟪W i,screenAxis n.val b⟫_ℝ) +
      r * (S i b * ⟪W b,screenAxis n.val i⟫_ℝ) := by
    change (metricPair (freeVariationTensor c z p)
      (r • ((0,screenAxis n.val i) : Four)) (r • ((0,screenAxis n.val b) : Four)) +
      minkowski (fderiv ℝ J n.val (screenAxis n.val i)) (r • ((0,screenAxis n.val b) : Four)) +
      minkowski (r • ((0,screenAxis n.val i) : Four)) (fderiv ℝ J n.val (screenAxis n.val b))) * _ = _
    rw [freeVariationTensor_screen c z p n.val hn]
    simp only [minkowski, Prod.smul_mk, smul_zero, neg_zero, mul_zero, zero_mul, zero_add,
      real_inner_smul_left, real_inner_smul_right]
    change (r^2 * (P*B*P) i b + r * ⟪W i,screenAxis n.val b⟫_ℝ +
      r * ⟪screenAxis n.val i,W b⟫_ℝ) * _ = _
    rw [real_inner_comm (screenAxis n.val i) (W b)]
    ring
  have hSwap : (∑ i : Axis, ∑ b : Axis, S i b * ⟪W b,screenAxis n.val i⟫_ℝ) =
      ∑ i : Axis, ∑ b : Axis, S i b * ⟪W i,screenAxis n.val b⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    have h : S b i = S i b := congrFun (congrFun hS i) b
    rw [h]
  calc
    _ = r^2 * dot3 (P*B*P) S +
        r * (∑ i : Axis, ∑ b : Axis, S i b * ⟪W i,screenAxis n.val b⟫_ℝ) +
        r * (∑ i : Axis, ∑ b : Axis, S i b * ⟪W b,screenAxis n.val i⟫_ℝ) := by
      unfold dot3
      simp_rw [hEq, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = _ := by
      rw [hB,hSwap]
      simp_rw [screen_inner_sum S n.val hn hSP]
      ring

private theorem polarQuadrupole_screen_properties (H : Harmonics) (j : Fin 5)
    {n : Space3} (hn : ‖n‖ = 1) :
    let S := tensorHarmonic H (polarQuadrupoleMode j) n
    Sᵀ = S ∧ Project n * S = S ∧ S * Project n = S ∧ dot3 (Project n) S = 0 := by
  dsimp only
  rw [polarQuadrupole_tensorHarmonic_eq H j n]
  have hA : ((2 : ℝ) • quadrupoleMatrix H j)ᵀ = (2 : ℝ) • quadrupoleMatrix H j := by
    rw [transpose_smul, (quadrupoleMatrix_symm H j).eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, ttproject_transpose n hn _ hA]
  · rw [Matrix.mul_smul, project_mul_ttproject n hn]
  · rw [Matrix.smul_mul, ttproject_mul_project n hn]
  · rw [dot3_eq_trace, project_transpose n hn, Matrix.mul_smul, project_mul_ttproject n hn,
      trace_smul, ttproject_trace n hn, smul_zero]

/-- The physical polar mode reads the freely propagated TT metric and the
angular derivative of the original displacement, at the unchanged mark. -/
theorem polarQuadrupole_matchedScreen_pointwise
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) (n : Angle) {r : ℝ} (hr : 0 < r) :
    let p : Four := (2 * I.center - r,r • n.val)
    let S := tensorHarmonic H (polarQuadrupoleMode j) n.val
    let J (m : Space3) := rayDisplacement U (m,r)
    dot3 (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) n.val r) 0) S =
      dot3 (Matrix.of (freeMetricEntry c z p)) S +
        (2 / r) * ∑ i : Axis, ∑ b : Axis, S i b * (fderiv ℝ J n.val (screenAxis n.val i)).2 b := by
  intro p S J
  obtain ⟨hS,hPS,hSP,hTr⟩ := polarQuadrupole_screen_properties H j
    (mem_sphere_zero_iff_norm.mp n.property)
  rw [matchedSky_shapeVariation_dot hz hU n hr hTr,
    screenVariation_contract_of_supported c I z U n r hS hPS hSP]
  field_simp [hr.ne']
  rfl


end QG.Scalar.Laboratory
