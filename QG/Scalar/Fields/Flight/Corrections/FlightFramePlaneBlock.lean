import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMatrix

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

def flightFramePlaneBlock (c : Constants) (H : DensityValues) (i j : AuxiliarySlot)
    (k l : Axis) : ℝ :=
  let D := flightFramePlaneAux (Pi.single k 1) (Pi.single j 1)
  let E := flightFramePlaneAux (Pi.single l 1) (Pi.single i 1)
  densityRatePair c H D E + densityRatePair c H E D

theorem flight_frame_plane_block (c : Constants) (H : DensityValues)
    (n : Axis → ℝ) (i j : AuxiliarySlot) :
    flightFramePlaneMatrix c H n i j =
      ∑ k, ∑ l, (n k * n l) * flightFramePlaneBlock c H i j k l := by
  let jet (a : AuxiliarySlot → ℝ) (u : Axis → ℝ) : AuxiliaryJetSpace :=
    Sum.elim (fun _ => 0) (fun p => u p.2 * a p.1)
  have hJet (a : AuxiliarySlot → ℝ) (u v : Axis → ℝ) (t : ℝ) :
      jet a (u + t • v) = jet a u + t • jet a v := by
    funext p
    rcases p with p | p
    · simp [jet]
    · simp only [jet, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hZero (D : DensityRates) : zeroRates.shiftBy D 1 = D := by
    cases D
    simp [zeroRates, DensityRates.shiftBy]
  have hRates (a : AuxiliarySlot → ℝ) (u v : Axis → ℝ) (t : ℝ) :
      flightFramePlaneAux (u + t • v) a =
        (flightFramePlaneAux u a).shiftBy (flightFramePlaneAux v a) t := by
    change ratesOfJet (jet a (u + t • v)) =
      (ratesOfJet (jet a u)).shiftBy (ratesOfJet (jet a v)) t
    rw [hJet]
    simpa only [one_smul, hZero] using
      ratesOfJet_shiftBy (D := zeroRates) (jet a u) (jet a v) 1 t
  let pair (a b : AuxiliarySlot → ℝ) (u v : Axis → ℝ) :=
    densityRatePair c H (flightFramePlaneAux u a) (flightFramePlaneAux v b) +
      densityRatePair c H (flightFramePlaneAux v b) (flightFramePlaneAux u a)
  have hSymm (a b : AuxiliarySlot → ℝ) (u v : Axis → ℝ) :
      pair a b u v = pair b a v u := add_comm _ _
  have hAffine (a b : AuxiliarySlot → ℝ) (u v w : Axis → ℝ) (t : ℝ) :
      pair a b (u + t • v) w = pair a b u w + t * pair a b v w := by
    simp only [pair, hRates, densityRatePair_affine_left, densityRatePair_affine_right]
    ring
  have hPairZero (a b : AuxiliarySlot → ℝ) (w : Axis → ℝ) : pair a b 0 w = 0 := by
    have h := hAffine a b 0 0 w 1
    simp only [smul_zero, add_zero, one_mul] at h
    linarith
  let L (a b : AuxiliarySlot → ℝ) (w : Axis → ℝ) : (Axis → ℝ) →ₗ[ℝ] ℝ := by
    refine ⟨⟨fun u => pair a b u w, ?_⟩, ?_⟩
    · intro u v
      simpa only [one_smul, one_mul] using hAffine a b u v w 1
    · intro t u
      simpa only [zero_add, hPairZero, RingHom.id_apply, smul_eq_mul] using hAffine a b 0 u w t
  have hExpand (a b : AuxiliarySlot → ℝ) (u v : Axis → ℝ) :
      pair a b u v = ∑ k, u k * pair a b (Pi.single k 1) v := by
    change L a b v u = ∑ k, u k * L a b v (Pi.single k 1)
    have h := congrArg (L a b v) (pi_single_expand u)
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  let a : AuxiliarySlot → ℝ := Pi.single j 1
  let b : AuxiliarySlot → ℝ := Pi.single i 1
  change pair a b n n = ∑ k, ∑ l, (n k * n l) * pair a b (Pi.single k 1) (Pi.single l 1)
  rw [hExpand a b n n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hSymm a b (Pi.single k 1) n, hExpand b a n (Pi.single k 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hSymm b a (Pi.single l 1) (Pi.single k 1), mul_assoc]

end QG.Scalar.Fields
