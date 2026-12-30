import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed
import QG.Geometry.Constraints.MatrixVariation

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_plane_scalar (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ)
    {Q : Mat3} (sym : Q.IsSymm) (trace : Q.trace = 0)
    (trans : ∀ j, (∑ i, n i * Q i j) = 0)
    (A : DensityRates) (u v : ℝ) :
    let D : DensityRates := ⟨0,0,v,fun i => n i * u,0,0⟩
    let F := fun t : ℝ => H.shiftBy ⟨Q,0,0⟩ t
    HasDerivAt (fun t => densityRatePair c (F t) A D + densityRatePair c (F t) D A) 0 0 := by
  intro D F
  let g (t : ℝ) := (F t).metric
  let V (t : ℝ) := Real.sqrt (g t).det
  let a : ℝ := (ψ^4)⁻¹
  let k : ℝ := -(a * a)
  have hG0 : g 0 = ψ^4 • (1 : Mat3) := by
    simp [g, F, DensityValues.shiftBy, hH]
  have hSym0 : (g 0).IsSymm := by
    rw [hG0]
    exact Matrix.isSymm_one.smul _
  have hDet : 0 < (g 0).det := by
    rw [hG0, Matrix.det_smul, Matrix.det_one, mul_one]
    positivity
  have hVar : MatVariation g Q := by
    intro i j
    change HasDerivAt (fun t : ℝ => H.metric i j + t * Q i j) (Q i j) 0
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (Q i j)).const_add (H.metric i j))
  have hInv0 : (g 0)⁻¹ = a • (1 : Mat3) := by
    let : Invertible (ψ^4) := invertibleOfNonzero (pow_ne_zero 4 hψ.ne')
    rw [hG0, Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one]
  have hTrace : dot3 (g 0)⁻¹ Q = 0 := by
    rw [hInv0, dot3_scale, dot3_comm (1 : Mat3) Q, trace_pair, trace, mul_zero]
  have hV : HasDerivAt V 0 0 := by
    simpa only [V, hTrace, zero_div, mul_zero] using hVar.volume hSym0 hDet
  have hV0 : V 0 ≠ 0 := (Real.sqrt_pos.2 hDet).ne'
  have hInv : MatVariation (fun t => (g t)⁻¹) (k • Q) := by
    have hd := hVar.inv hDet
    rw [hInv0, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← neg_smul] at hd
    exact hd
  have hLine (i j : Axis) : HasDerivAt (fun t => (g t)⁻¹ i j) (k * Q i j) 0 := hInv i j
  have hContract (j : Axis) :
      HasDerivAt (fun t => ∑ i, (g t)⁻¹ i j * (n i * u)) 0 0 ∧
      HasDerivAt (fun t => ∑ i, (g t)⁻¹ j i * (n i * u)) 0 0 := by
    have hColumn : (∑ i, (k * Q i j) * (n i * u)) = 0 := by
      calc
        _ = (k * u) * (∑ i, n i * Q i j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [trans j, mul_zero]
    have hRow : (∑ i, (k * Q j i) * (n i * u)) = 0 := by
      simpa only [sym.apply j] using hColumn
    constructor
    · simpa only [hColumn] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hLine i j).mul_const (n i * u))
    · simpa only [hRow] using
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hLine j i).mul_const (n i * u))
  let G₁ (t : ℝ) := ∑ i, ∑ j, (g t)⁻¹ i j * A.scalarGrad i * (n j * u)
  let G₂ (t : ℝ) := ∑ i, ∑ j, (g t)⁻¹ i j * (n i * u) * A.scalarGrad j
  have hG₁ : HasDerivAt G₁ 0 0 := by
    have he : G₁ = fun t => ∑ i, A.scalarGrad i * ∑ j, (g t)⁻¹ i j * (n j * u) := by
      funext t
      simp only [G₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    simpa only [mul_zero, Finset.sum_const_zero] using
      (HasDerivAt.fun_sum fun i _ => ((hContract i).2.const_mul (A.scalarGrad i)))
  have hG₂ : HasDerivAt G₂ 0 0 := by
    have he : G₂ = fun t => ∑ j, (∑ i, (g t)⁻¹ i j * (n i * u)) * A.scalarGrad j := by
      funext t
      simp only [G₂, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [he]
    simpa only [zero_mul, Finset.sum_const_zero] using
      (HasDerivAt.fun_sum fun j _ => ((hContract j).1.mul_const (A.scalarGrad j)))
  have hDen : HasDerivAt (fun t => 2 * V t) 0 0 := by
    simpa only [mul_zero] using hV.const_mul 2
  have hTerm {G : ℝ → ℝ} (hG : HasDerivAt G 0 0) (w b : ℝ) :
      HasDerivAt (fun t => (1 + H.lapseCorrection) *
        (w / (2 * V t) + V t / 2 * G t) + b) 0 0 := by
    have hm : HasDerivAt (fun t => w / (2 * V t)) 0 0 := by
      simpa only [zero_mul, mul_zero, sub_zero, zero_div] using
        (hasDerivAt_const (0 : ℝ) w).fun_div hDen (mul_ne_zero (by norm_num) hV0)
    have hg : HasDerivAt (fun t => V t / 2 * G t) 0 0 := by
      simpa only [zero_div, zero_mul, mul_zero, add_zero] using (hV.div_const 2).fun_mul hG
    simpa only [add_zero, mul_zero] using ((hm.fun_add hg).const_mul (1 + H.lapseCorrection)).add_const b
  have hAD :
      HasDerivAt (fun t => densityRatePair c (F t) A D) 0 0 := by
    refine (hTerm hG₁ (A.scalarMomentum * v)
      (∑ i, H.shift i * (A.scalarMomentum * (n i * u)))).congr_of_eventuallyEq ?_
    refine .of_forall fun t => ?_
    simp [densityRatePair, D, F, DensityValues.shiftBy, V, g, G₁, connectionOfRates,
      connectionPair, connFlux, metricLieOfRates, dot3]
  have hDA :
      HasDerivAt (fun t => densityRatePair c (F t) D A) 0 0 := by
    refine (hTerm hG₂ (v * A.scalarMomentum)
      (∑ i, H.shift i * (v * A.scalarGrad i))).congr_of_eventuallyEq ?_
    refine .of_forall fun t => ?_
    simp [densityRatePair, D, F, DensityValues.shiftBy, V, g, G₂, connectionOfRates,
      connectionPair, connFlux, metricLieOfRates, dot3]
  simpa only [add_zero] using hAD.fun_add hDA

end QG.Scalar.Fields
