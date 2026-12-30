import QG.Scalar.Fields.Peierls.WaitCompactChartRay
import QG.Scalar.Fields.Peierls.WaitGaugeTraceBoundary
import QG.Scalar.Fields.Peierls.WaitGaugeEulerTransport

/-! The affine ADM ray has the same Euler variation as the covariant ray. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private admFrame_parameter_direction from QG.Scalar.Fields.Peierls.WaitBoundaryParameter
open private assemble_contDiffOn_entries from QG.Scalar.Fields.Peierls.WaitGaugeTraceBoundary

private abbrev Param := ℝ × Four

/-- The affine ADM ray uses exactly the coefficient directions extracted
from the original symmetric covariant variation. -/
theorem hasDerivAt_assemble_boundaryVariations {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {m : Metric4} {q : Four}
    (hh : (h q).PosDef) (hN : N q ≠ 0) (hm : (m q).IsSymm) (i j : Index) :
    HasDerivAt (fun s : ℝ => assemble (h q + s • boundarySpatialVariation m q)
      (N q + s * boundaryLapseVariation N V m q)
      (fun k => V k q + s * boundaryShiftVariation h V m k q) i j) (m q i j) 0 := by
  let H (s : ℝ) := h q + s • boundarySpatialVariation m q
  let A (s : ℝ) := N q + s * boundaryLapseVariation N V m q
  let B (s : ℝ) (k : Axis) := V k q + s * boundaryShiftVariation h V m k q
  let M (s : ℝ) := assemble (H s) (A s) (B s)
  have hH (i j : Axis) : HasDerivAt (fun s => H s i j) (boundarySpatialVariation m q i j) 0 :=
    hasDerivAt_affine_value _ _
  have hA : HasDerivAt A (boundaryLapseVariation N V m q) 0 := hasDerivAt_affine_value _ _
  have hB (k : Axis) : HasDerivAt (fun s => B s k) (boundaryShiftVariation h V m k q) 0 :=
    hasDerivAt_affine_value _ _
  have hDiff (i j : Index) : DifferentiableAt ℝ (fun s => M s i j) 0 := by
    exact (assemble_contDiffOn_entries (O := univ)
      (fun i j => (contDiff_const.add (contDiff_id.mul contDiff_const) :
        ContDiff ℝ ∞ (fun s => H s i j)).contDiffOn)
      ((contDiff_const.add (contDiff_id.mul contDiff_const) : ContDiff ℝ ∞ A).contDiffOn)
      (fun k => (contDiff_const.add (contDiff_id.mul contDiff_const) :
        ContDiff ℝ ∞ (fun s => B s k)).contDiffOn)
      i j).contDiffAt (by simp) |>.differentiableAt (by simp)
  let D := Matrix.of (fun i j => deriv (fun s => M s i j) 0)
  have hD (i j : Index) : HasDerivAt (fun s => M s i j) (D i j) 0 :=
    (hDiff i j).hasDerivAt
  have hh₀ : (h q).IsSymm := Matrix.isHermitian_iff_isSymm.mp hh.1
  have hms : (spatialBlock (m q)).IsSymm := hm.submatrix Fin.succ
  have hFrame := admFrame_parameter_direction hH hA hB hD (Eventually.of_forall fun s => by
    refine ⟨?_,rfl⟩
    change (h q + s • spatialBlock (m q))ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_smul,hh₀.eq,hms.eq]
    rfl)
  let Q := shiftFrame (fun k => V k q)
  have he : Qᵀ * D * Q = Qᵀ * m q * Q := by
    have hM := frameMetric_eq_admFrameVariation (h := h) (N := N) (V := V) hh hN hm
    simp only [H,A,B,zero_smul,zero_mul,add_zero] at hFrame
    have hFrame' : Qᵀ * D * Q =
        admFrameVariation h N (boundaryLapseVariation N V m) (boundaryShiftVariation h V m)
          (boundarySpatialVariation m) q := hFrame
    exact hFrame'.trans hM.symm
  have hQ : IsUnit Q.det := shiftFrame_isUnit_det _
  have hQt : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
  have hCancel (K : Tensor) : (Qᵀ)⁻¹ * (Qᵀ * K * Q) * Q⁻¹ = K := by
    have hAssoc : (Qᵀ)⁻¹ * (Qᵀ * K * Q) = (((Qᵀ)⁻¹ * Qᵀ) * K) * Q := by
      simp only [Matrix.mul_assoc]
    rw [hAssoc,Matrix.nonsing_inv_mul _ hQt,one_mul,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hQ,mul_one]
  have hEq : D = m q := by
    simpa only [hCancel] using congrArg (fun K : Tensor => (Qᵀ)⁻¹ * K * Q⁻¹) he
  rw [← hEq]
  exact hD i j

/-- On any open patch of regular ADM fields, one may use the affine chart
lapse and shift in the compact comparison and retain the original covariant
Euler derivative. -/
theorem restoredADMChart_sameTangent {O : Set Param} {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {g m : Metric4}
    (hg : ∀ q, (0,q) ∈ O → g q = assemble (h q) (N q) (fun k => V k q))
    (hPos : ∀ q, (0,q) ∈ O → (h q).PosDef ∧ N q ≠ 0 ∧ (m q).IsSymm)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z : Param => g z.2 i j + z.1 * m z.2 i j) O)
    (hH : ∀ i j, ContDiffOn ℝ ∞
      (fun z : Param => h z.2 i j + z.1 * boundarySpatialVariation m z.2 i j) O)
    (hN : ContDiffOn ℝ ∞ (fun z : Param => N z.2 + z.1 * boundaryLapseVariation N V m z.2) O)
    (hV : ∀ k, ContDiffOn ℝ ∞ (fun z : Param => V k z.2 + z.1 * boundaryShiftVariation h V m k z.2) O)
    (i j : Index) :
    SameParameterTangent O (fun z => g z.2 i j + z.1 * m z.2 i j)
      (fun z => assemble (h z.2 + z.1 • boundarySpatialVariation m z.2)
        (N z.2 + z.1 * boundaryLapseVariation N V m z.2)
        (fun k => V k z.2 + z.1 * boundaryShiftVariation h V m k z.2) i j) := by
  refine ⟨hG i j, assemble_contDiffOn_entries (H := fun z : Param =>
    h z.2 + z.1 • boundarySpatialVariation m z.2) hH hN hV i j, ?_, ?_⟩
  · intro q hq
    simp only [hg q hq,zero_smul,zero_mul,add_zero]
  · intro q hq
    obtain ⟨hp,hn,hm⟩ := hPos q hq
    refine ⟨m q i j, ?_, hasDerivAt_assemble_boundaryVariations hp hn hm i j⟩
    exact hasDerivAt_affine_value (g q i j) (m q i j)

end QG.Scalar.Fields
