import QG.Scalar.Geometry.Radial.Evolution.RadialTensorStressRemainder
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

/-! The full tensor momentum generator with its actual frozen
advection and wave coefficient. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem tensor_momentum_remainder (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      units.kappa * (r.gen s x).momentum i j -
      (∑ k, (A.a r.t).2.2 k x * partialD (velocity (r.free s) (tt i j)) k x) -
      radialPrincipalWeight A r.t x (tt i j) (some i) * grad2 (position (r.free s) (tt i j)) x) := by
  refine ((tensor_momentum_transport_remainder (A := A) hK hC i j).sub
    (tensor_stress_remainder hK hC i j)).eventuallyEq fun r x => Filter.Eventually.of_forall fun s => ?_
  change _ - _ - (_ + _) = units.kappa *
    (Hamiltonian.momentumLie (r.momentum s) (r.shift s) x i j -
      Hamiltonian.stress units (Energy.data (r.free s)) (Energy.potentials (r.aux s))
        (r.lapse s) x i j) - _ - _
  ring

theorem gen_tensor_momentum_priced (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      RadialRateJets (B * r.weight) (d r) ∧ ∀ x,
      HasDerivAt (fun s => units.kappa * (r.gen s x).momentum i j)
        (d r x + (∑ k, (A.a r.t).2.2 k x * partialD (velocity r.w (tt i j)) k x) +
          radialPrincipalWeight A r.t x (tt i j) (some i) * grad2 (position r.w (tt i j)) x) 0 := by
  obtain ⟨B,hB,d,hd⟩ := tensor_momentum_remainder (A := A) hK hC i j
  refine ⟨B,hB,d,fun r => ⟨(hd r).2.2.2,fun x => ?_⟩⟩
  have hP := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (r.free_velocity_word (tt i j) [k] x).const_mul ((A.a r.t).2.2 k x)
  have hQ : HasDerivAt (fun s => grad2 (position (r.free s) (tt i j)) x)
      (grad2 (position r.w (tt i j)) x) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => r.free_position_word (tt i j) [k,k] x
  have h := (((hd r).1 x).add hP).add (hQ.const_mul (radialPrincipalWeight A r.t x (tt i j) (some i)))
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply,spatialDerivative,List.foldr_cons,List.foldr_nil]
  change units.kappa * (r.gen s x).momentum i j =
    _ - _ - _ + _ + _
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
