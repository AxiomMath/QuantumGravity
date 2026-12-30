import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneKernel
import QG.Scalar.Geometry.Dirichlet.RateExpansion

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

def flightFramePlaneMatrix (c : Constants) (H : DensityValues) (n : Axis → ℝ) :
    Matrix AuxiliarySlot AuxiliarySlot ℝ :=
  Matrix.of fun i j =>
    let D := flightFramePlaneAux n (Pi.single j 1)
    let E := flightFramePlaneAux n (Pi.single i 1)
    densityRatePair c H D E + densityRatePair c H E D

theorem flight_frame_plane_matrix (c : Constants) (H : DensityValues) (n : Axis → ℝ)
    (a b : AuxiliarySlot → ℝ) :
    let M := flightFramePlaneMatrix c H n
    (∑ i, (M.mulVec a) i * b i) =
      densityRatePair c H (flightFramePlaneAux n a) (flightFramePlaneAux n b) +
      densityRatePair c H (flightFramePlaneAux n b) (flightFramePlaneAux n a) := by
  intro M
  let jet (u : AuxiliarySlot → ℝ) : AuxiliaryJetSpace :=
    Sum.elim (fun _ => 0) (fun p => n p.2 * u p.1)
  have hJet (u v : AuxiliarySlot → ℝ) (t : ℝ) :
      jet (u + t • v) = jet u + t • jet v := by
    funext p
    rcases p with p | p
    · simp [jet]
    · simp only [jet, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hZero (D : DensityRates) : zeroRates.shiftBy D 1 = D := by
    cases D
    simp [zeroRates, DensityRates.shiftBy]
  have hRates (u v : AuxiliarySlot → ℝ) (t : ℝ) :
      flightFramePlaneAux n (u + t • v) =
        (flightFramePlaneAux n u).shiftBy (flightFramePlaneAux n v) t := by
    change ratesOfJet (jet (u + t • v)) = (ratesOfJet (jet u)).shiftBy (ratesOfJet (jet v)) t
    rw [hJet]
    simpa only [one_smul, hZero] using
      ratesOfJet_shiftBy (D := zeroRates) (jet u) (jet v) 1 t
  let pair (u v : AuxiliarySlot → ℝ) :=
    densityRatePair c H (flightFramePlaneAux n u) (flightFramePlaneAux n v) +
      densityRatePair c H (flightFramePlaneAux n v) (flightFramePlaneAux n u)
  have hSymm (u v : AuxiliarySlot → ℝ) : pair u v = pair v u := add_comm _ _
  have hAffine (u v w : AuxiliarySlot → ℝ) (t : ℝ) :
      pair (u + t • v) w = pair u w + t * pair v w := by
    simp only [pair, hRates, densityRatePair_affine_left, densityRatePair_affine_right]
    ring
  have hPairZero (w : AuxiliarySlot → ℝ) : pair 0 w = 0 := by
    have h := hAffine 0 0 w 1
    simp only [smul_zero, add_zero, one_mul] at h
    linarith
  let L (w : AuxiliarySlot → ℝ) : (AuxiliarySlot → ℝ) →ₗ[ℝ] ℝ := by
    refine ⟨⟨fun u => pair u w, ?_⟩, ?_⟩
    · intro u v
      simpa only [one_smul, one_mul] using hAffine u v w 1
    · intro t u
      simpa only [zero_add, hPairZero, RingHom.id_apply, smul_eq_mul] using hAffine 0 u w t
  have hExpand (u v : AuxiliarySlot → ℝ) :
      pair u v = ∑ j, u j * pair (Pi.single j 1) v := by
    change L v u = ∑ j, u j * L v (Pi.single j 1)
    have h := congrArg (L v) (pi_single_expand u)
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  change (∑ i, (M.mulVec a) i * b i) = pair a b
  rw [hSymm a b, hExpand b a]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hSymm (Pi.single i 1) a, hExpand a (Pi.single i 1), mul_comm _ (b i)]
  apply congrArg (fun t : ℝ => b i * t)
  change (∑ j, M i j * a j) = _
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem flight_frame_plane_nonsingular (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3))
    (n : Axis → ℝ) (hn : n ≠ 0) :
    IsUnit (flightFramePlaneMatrix c H n).det := by
  let M := flightFramePlaneMatrix c H n
  change IsUnit M.det
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  have hSub : M.mulVec (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  apply sub_eq_zero.mp
  apply flight_frame_plane_kernel c H hψ hH n hn (a - b)
  intro d
  have hPair := flight_frame_plane_matrix c H n (a - b) d
  change (∑ i, (M.mulVec (a - b)) i * d i) = _ at hPair
  rw [← hPair, hSub]
  simp

end QG.Scalar.Fields
