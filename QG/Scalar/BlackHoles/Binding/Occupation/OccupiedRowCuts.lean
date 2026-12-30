import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAttachedCut
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedShellCharges

/-! Hard-energy and remaining-momentum cuts on the actual moving-row attachment. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open scoped Classical

namespace QG.Scalar.Binding.OccupiedRowCuts

private theorem commute_and_adjoint {H K : Hilbert} (J : Iso H K) {T : Op K}
    (hT : IsSelfAdjoint T) (S : H.E → H.E) (hcut : ∀ u, J (S u) = T (J u)) :
    Commute (projector J) T ∧ ∀ v, J.toContinuousLinearMap.adjoint (T v) =
      S (J.toContinuousLinearMap.adjoint v) := by
  let P := projector J
  have hJ (u : H.E) : J.toContinuousLinearMap.adjoint (J u) = u :=
    DFunLike.congr_fun J.adjoint_comp_self u
  have hP : star P = P := by
    change (projector J).adjoint = projector J
    rw [projector, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hleft : P * (T * P) = T * P := by
    apply ContinuousLinearMap.ext
    intro v
    change J (J.toContinuousLinearMap.adjoint (T (J (J.toContinuousLinearMap.adjoint v)))) =
      T (J (J.toContinuousLinearMap.adjoint v))
    rw [← hcut, hJ]
  have hright : (P * T) * P = P * T := by
    simpa only [star_mul, hP, hT.star_eq] using congrArg star hleft
  have hcomm : P * T = T * P := hright.symm.trans ((mul_assoc P T P).trans hleft)
  refine ⟨hcomm, fun v => J.injective ?_⟩
  have hv := DFunLike.congr_fun hcomm v
  change J (J.toContinuousLinearMap.adjoint (T v)) = T (J (J.toContinuousLinearMap.adjoint v)) at hv
  exact hv.trans (hcut _).symm

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {C τ R : ℝ} {first : ℕ} (D : MovingRowSet.Supply p first C τ) (a : Cell) (X : Charges x)

/-- The hard-energy projector commutes with the physical row projection and
pulls back along the attachment adjoint to the energy cut on the base. -/
theorem hard_cut (hr : OccupiedSeparation.Ready X.edge R) (hactive : active R a.dyad)
    (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty) {U : Set ℝ} (hU : MeasurableSet U) :
    let J := MovingRowSet.attachment x D a
    Commute (projector J) (X.hard.P U) ∧
      ∀ v, J.toContinuousLinearMap.adjoint (X.hard.P U v) =
        OccupiedBaseCut.input (measurable_fst hU) (J.toContinuousLinearMap.adjoint v) := by
  apply commute_and_adjoint (MovingRowSet.attachment x D a) (X.hard.symm U hU)
  intro v
  refine OccupiedAttachedCut.attachment_cut x D a hfirst hband (measurable_fst hU) (X.hard.P U)
    (fun d k σ => sectorCharge c 1 X.edge true d k σ ∈ U) ?_ (fun u d => X.H U hU d u) ?_ v
  · intro d k σ π
    rw [OccupiedCharges.sectorCharge_perm]
  · dsimp only
    intro n l q t f hs
    rw [OccupiedShellCharges.sectorCharge_eq_hard_energy hs hr X.high.1.le hactive]
    rfl

/-- The remaining-momentum projector commutes with the physical row projection
and pulls back along the attachment adjoint to the momentum cut on the base. -/
theorem momentum_cut (hr : OccupiedSeparation.Ready X.edge R) (hactive : active R a.dyad)
    (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty) {U : Set Space3}
    (hU : MeasurableSet U) :
    let J := MovingRowSet.attachment x D a
    Commute (projector J) (OccupiedCharges.cut x R U) ∧
      ∀ v, J.toContinuousLinearMap.adjoint (OccupiedCharges.cut x R U v) =
        OccupiedBaseCut.input (measurable_snd hU) (J.toContinuousLinearMap.adjoint v) := by
  apply commute_and_adjoint (MovingRowSet.attachment x D a)
    (OccupiedCharges.cut_projection x R hU).isSelfAdjoint
  intro v
  refine OccupiedAttachedCut.attachment_cut x D a hfirst hband (measurable_snd hU) (OccupiedCharges.cut x R U)
    (fun _ k _ => OccupiedCharges.remaining c R k ∈ U) ?_
    (fun u d => OccupiedCharges.cut_wave x R hU d u) ?_ v
  · intro d k _ π
    rw [OccupiedCharges.remaining_perm]
  · dsimp only
    intro n l q t f hs
    rw [OccupiedShellCharges.remaining_eq_hard_add_filling hs hr hactive]
    rfl

end QG.Scalar.Binding.OccupiedRowCuts
