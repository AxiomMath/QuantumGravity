import QG.Scalar.Laboratory.Communication.Probes.PlanePartial
import QG.Scalar.Laboratory.Communication.Probes.PlaneScreen
import QG.Scalar.Laboratory.Communication.Probes.ProbeDouble

/-! The Riesz representative of the second open slot. The
reflection and the screen ensure that this is the physical real
section, including for tensor components. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private planes_frame from QG.Scalar.Laboratory.Communication.Probes.ProbePlane

def planeLeg (L : Spins 3 → MomentumPair → ℂ) (F : Amp) : Amp :=
  ∑ i, screened (i 2) (partialPlane (L i) fun k => F k (i 1))

variable {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}

theorem Represents.leg_frame (h : Represents P L) (u : realFrameSpace) :
    frameRep (leg P u) =ᵐ[volume] planeLeg L (frameRep u) := by
  let G (i : Spins 3) := screened (i 2) (partialPlane (L i) fun k => frameRep u k (i 1))
  have hG (i : Spins 3) : RealSection (G i) :=
    screened_real _ (partialPlane_mem (h.1 i) ((frameRep_real u).1.1 _))
      (partialPlane_real (L i) u (i 1))
  let w (i : Spins 3) := realFrameOfAmp (G i) (hG i)
  have hRep (i : Spins 3) : frameRep (w i) =ᵐ[volume] G i := realFrameOfAmp_rep _ _
  have hLeg : leg P u = ∑ i, w i := by
    apply ext_inner_right ℝ
    intro v
    have he (i : Spins 3) :
        (⟪w i, v⟫_ℝ : ℂ) =
          ∫ p, realPlane (L i) p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2) := by
      rw [← realFrame_pair_rep, realFrame_pair_congr (hRep i) EventuallyEq.rfl,
        screened_pair _ (partialPlane_real _ _ _) (frameRep_real v).1]
      exact partialPlane_pair (h.1 i) ((frameRep_real u).1.1 _) ((frameRep_real v).1.1 _)
    have hu : ⟪leg P u,v⟫_ℝ = P.B u v := riesz_apply (P.B u) v
    rw [hu, sum_inner]
    apply Complex.ofReal_injective
    rw [← planes_frame h, Complex.ofReal_sum, planes]
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  have hSum (s : Finset (Spins 3)) :
      frameRep (∑ i ∈ s, w i : realFrameSpace) =ᵐ[volume] ∑ i ∈ s, G i := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Submodule.coe_zero] using realFrame_rep_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (frameRep_add _ _).trans ((hRep i).add ih)
  rw [hLeg]
  exact hSum _

end QG.Scalar.Measurements.Laboratory.ProbeTerm
