import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentInverse

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

attribute [local instance] flightFrameTopology frameTangentTopology

open private frame_exp_intertwines from QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp
open private frameExponentialEquiv from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential

theorem flight_frame_tangent_rotate (A B : FrameOp)
    (hA : ∀ u, A (Complex.I • u) = -Complex.I • A u) (u v : amplitudeSpace) :
    let T := NormedSpace.exp (flightFrameTangentOp (-A) (-B))
    let P := NormedSpace.exp (-A)
    let Q := NormedSpace.exp A
    T (u,v) = (P u,(T (u,0)).2 + P v) ∧
    P (Q u) = u ∧ Q (P u) = u ∧ Q u = -Complex.I • P (Complex.I • u) := by
  intro T P Q
  let K := flightFrameTangentOp (-A) (-B)
  have hTop : (T (u,0)).1 = P u :=
    frame_exp_intertwines (ContinuousLinearMap.fst ℝ amplitudeSpace amplitudeSpace)
      K (-A) (fun _ => rfl) (u,0)
  have hBottom : T (0,v) = (0,P v) := by
    let i := ContinuousLinearMap.inr ℝ amplitudeSpace amplitudeSpace
    have hi (x : amplitudeSpace) : i ((-A) x) = K (i x) := by
      change (0, (-A) x) = ((-A) 0, (-B) 0 + (-A) x)
      simp only [map_zero, zero_add]
    exact (frame_exp_intertwines i (-A) K hi v).symm
  have hSplit : T (u,v) = (P u,(T (u,0)).2 + P v) := by
    rw [show (u,v) = (u,0) + (0,v) by simp, map_add, hBottom]
    exact Prod.ext (by simpa only [Prod.fst_add, add_zero] using hTop) rfl
  let e := frameExponentialEquiv A
  refine ⟨hSplit, e.symm_apply_apply u, e.apply_symm_apply u, ?_⟩
  let J : FrameOp := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
  have hJ (x : amplitudeSpace) : J (A x) = (-A) (J x) := by
    change Complex.I • A x = -A (Complex.I • x)
    rw [hA x, neg_smul Complex.I (A x), neg_neg]
  have h := frame_exp_intertwines J A (-A) hJ u
  change Complex.I • Q u = P (Complex.I • u) at h
  rw [← h, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

end QG.Scalar.Fields
