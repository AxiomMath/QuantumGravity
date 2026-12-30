import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneConnection
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneTransport
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneKinetic
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneKernel

/-! The principal rate form on a moving conformal slice. Its free
argument pairs with the arbitrary lapse, shift and potential slots
of a second plane. -/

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

def FlightFrameTT (n : Axis → ℝ) (Q : Mat3) : Prop :=
  Q.IsSymm ∧ Q.trace = 0 ∧ ∀ j, (∑ i, n i * Q i j) = 0

private theorem tt_scale {n : Axis → ℝ} {Q : Mat3} (h : FlightFrameTT n Q) (c : ℝ) :
    FlightFrameTT n (c • Q) := by
  refine ⟨?_,?_,fun j => ?_⟩
  · rw [Matrix.IsSymm,transpose_smul,h.1]
  · rw [Matrix.trace_smul,h.2.1,smul_zero]
  · simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm (n _) c,← Finset.mul_sum,h.2.2,mul_zero]

private theorem plane_rates (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ)
    {Q P R : Mat3} (hQ : FlightFrameTT n Q) (hP : FlightFrameTT n P)
    (hR : R.IsSymm) (u v r : ℝ) (w : Axis → ℝ) (E : DensityRates)
    (hE : ∀ k i j, E.metricGrad k i j = n k * R i j)
    (hGrad : ∀ i, E.scalarGrad i = n i * r) (hShift : ∀ i j, E.shiftGrad i j = n i * w j) :
    let D : DensityRates := ⟨fun k i j => n k * Q i j,P,v,fun i => n i * u,0,0⟩
    densityRatePair c H D E + densityRatePair c H E D =
      (1+H.lapseCorrection) *
        (2*c.gamma*ψ^2*dot3 P E.momentum + ψ^2*(∑ i, n i^2)*u*r +
          v*E.scalarMomentum/ψ^6 + (∑ i, n i^2)*dot3 Q R/(2*ψ^6*c.gamma)) +
      (∑ i, H.shift i*n i)*(dot3 Q E.momentum + dot3 R P + v*r + E.scalarMomentum*u) := by
  intro D
  have hD (k i j) : D.metricGrad k i j = n k * Q i j := rfl
  obtain ⟨hFlux,hConn⟩ := flight_frame_plane_connection H hψ hH n hQ.1 hQ.2.1 hQ.2.2 hR hD hE
  have hLie := (flight_frame_plane_transport H hH n hP.1 hP.2.1 hP.2.2).1 hE hShift
  have hDtransport : metricLieOfRates H D = (∑ i, H.shift i*n i) • Q := by
    ext i j
    simp only [metricLieOfRates,Matrix.of_apply,hD,show D.shiftGrad = 0 from rfl,Pi.zero_apply,
      mul_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  have hK := flight_frame_plane_kinetic c H hψ hH n (P := P) (S := E.momentum)
    hP.2.1 u v r E.scalarMomentum
  have hScalar (a b : ℝ) :
      (∑ i, H.shift i * (a * (n i * b))) = (∑ i, H.shift i*n i) * (a*b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [densityRatePair,hFlux,show D.lapseGrad = 0 from rfl,Pi.zero_apply,zero_mul,mul_zero,
    Finset.sum_const_zero,zero_div,add_zero,hDtransport,dot3_scale,show D.momentum = P from rfl,
    show D.scalarMomentum = v from rfl,show D.scalarGrad = fun i => n i * u from rfl,
    hGrad,hLie,hScalar]
  linear_combination (1+H.lapseCorrection) * hK - (1+H.lapseCorrection)/c.gamma * hConn

def flightFramePlaneFree (c : Constants) (n : Axis → ℝ) (Q P : Mat3) (u v : ℝ) : DensityRates :=
  ⟨fun k i j => n k * (c.kappa • Q) i j,c.kappa⁻¹ • P,v,fun i => n i * u,0,0⟩

private theorem plane_scaled_right (a : ℝ) (Q P : Mat3) :
    dot3 Q (a • P) = a * dot3 Q P := by rw [dot3_comm,dot3_scale,dot3_comm]

/-- Exact principal pairing before any selection of lower order
coefficients. The input may have both tensor and scalar slots.
Only the configuration part of the test must be symmetric. -/
theorem flight_frame_plane_principal (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) (n : Axis → ℝ)
    {Q P R : Mat3} (hQ : FlightFrameTT n Q) (hP : FlightFrameTT n P)
    (hR : R.IsSymm) (S : Mat3) (u v r s : ℝ) (a : AuxiliarySlot → ℝ) :
    let D := flightFramePlaneFree c n Q P u v
    let E := (flightFramePlaneFree c n R S r s).shiftBy (flightFramePlaneAux n a) 1
    densityRatePair c H D E + densityRatePair c H E D =
      (1+H.lapseCorrection) *
        (((∑ i, n i^2)*dot3 Q R + v*s)/ψ^6 + ψ^2*(dot3 P S + (∑ i, n i^2)*u*r)) +
      (∑ i, H.shift i*n i)*(dot3 Q S + dot3 P R + v*r + s*u) := by
  intro D E
  let b := a (false,none)
  let t := fun i => a (false,some i)
  let M := c.kappa • R + b • (1 : Mat3)
  have hM : M.IsSymm := by
    simp only [M,Matrix.IsSymm,transpose_add,transpose_smul,show Rᵀ = R from hR,transpose_one]
  have hE (k i j) : E.metricGrad k i j = n k * M i j := by
    simp only [E,M,b,DensityRates.shiftBy,flightFramePlaneFree,flightFramePlaneAux,ratesOfJet,
      Sum.elim_inr,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,one_mul,kr]
    ring
  have hGrad (i) : E.scalarGrad i = n i * r := by
    simp [E,DensityRates.shiftBy,flightFramePlaneFree,flightFramePlaneAux,ratesOfJet]
  have hShift (i j) : E.shiftGrad i j = n i * a (true,some j) := by
    simp [E,DensityRates.shiftBy,flightFramePlaneFree,flightFramePlaneAux,ratesOfJet]
  have hS : E.scalarMomentum = s := by
    simp [E,DensityRates.shiftBy,flightFramePlaneFree,flightFramePlaneAux,ratesOfJet]
  have hRtest {A : Mat3} (hA : FlightFrameTT n A) : dot3 M A = c.kappa * dot3 R A := by
    dsimp only [M]
    rw [dot3_add_left,dot3_scale,
      (flight_frame_plane_transport H hH n hA.1 hA.2.1 hA.2.2).2.1,add_zero]
  have hStest {A : Mat3} (hA : FlightFrameTT n A) : dot3 A E.momentum = c.kappa⁻¹ * dot3 A S := by
    have hLong := (flight_frame_plane_transport H hH n hA.1 hA.2.1 hA.2.2).2.2 t
    have hMom : E.momentum = c.kappa⁻¹ • S + (flightFramePlaneAux n a).momentum := by
      change c.kappa⁻¹ • S + (1:ℝ) • (flightFramePlaneAux n a).momentum = _
      rw [one_smul]
    rw [hMom,dot3_comm,dot3_add_left,dot3_scale,show dot3 (flightFramePlaneAux n a).momentum A = 0
      from hLong,add_zero,dot3_comm]
  refine (plane_rates c H hψ hH n (tt_scale hQ c.kappa) (tt_scale hP c.kappa⁻¹)
    hM u v r (fun i => a (true,some i)) E hE hGrad hShift).trans ?_
  rw [hS,dot3_scale,dot3_scale,dot3_scale,plane_scaled_right,hStest hP,hStest hQ,
    dot3_comm Q M,hRtest hQ,hRtest hP,dot3_comm R Q,dot3_comm R P]
  have hγ : c.gamma = c.kappa^2/2 := by linarith only [kappa_sq c]
  rw [hγ]
  field_simp [(kappa_pos c).ne',hψ.ne']
  ring

end QG.Scalar.Fields
