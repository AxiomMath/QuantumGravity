import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRadix
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterActions

/-! Radix reindexing preserves section rotations and travelling matrix elements. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PrivateRadixRotation

set_option maxHeartbeats 1800000

open MovingCellCoefficients (Base State)
open MovingCellInternal (internal)
open MovingCellSections (curry)
open MovingAttachmentRotation (restLift withMagnetic signedSpinEntry internalRotate internalRotate_apply
  sectionRotate sectionRotate_ae)
open OccupiedOuterActions (act act_ae)
open OccupiedOuterRead (Sections)

local notation "base" => (volume : Measure Base)

variable {c : Constants} (x : Realized c) (a : Cell) {first N M : ℕ}
    (hN : 0 < N) (hM : 0 < M)

private theorem internal_rotate (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (u : (internal x.H N).E) :
    PrivateRadix.internal x.H hN hM (internalRotate x a A hA N u) =
      internalRotate x a A hA M (PrivateRadix.internal x.H hN hM u) := by
  apply lp.ext
  funext j
  obtain ⟨i, rfl⟩ := (PrivateRadix.labels hN hM).surjective j
  rw [PrivateRadix.internal_apply, internalRotate_apply, internalRotate_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  let w : ℂ := conj (signedSpinEntry a (restLift A hA) i.1.2.2.1 i.1.2.2.2 l)
  change w • x.F.boost A (u (withMagnetic i l)) =
    w • x.F.boost A (PrivateRadix.internal x.H hN hM u
      (PrivateRadix.labels hN hM (withMagnetic i l)))
  exact congrArg (fun t : x.H.E => w • x.F.boost A t)
    (PrivateRadix.internal_apply x.H hN hM u (withMagnetic i l)).symm

/-- A rotated pair of sections remains a rotated pair after radix reindexing. -/
theorem sectionRotate_state (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (v v' : State a c first N)
    (h : curry x v' = sectionRotate x a A hA N (curry x v)) :
    curry x (PrivateRadix.state a c first hN hM v') =
      sectionRotate x a A hA M (curry x (PrivateRadix.state a c first hN hM v)) := by
  let u : Sections x.H N := curry x v
  let u' : Sections x.H N := curry x v'
  let w : Sections x.H M := curry x (PrivateRadix.state a c first hN hM v)
  let w' : Sections x.H M := curry x (PrivateRadix.state a c first hN hM v')
  let P := vacancyIsometryTotals (restLift A hA).momentum.symm
  let J := PrivateRadix.internal x.H hN hM
  have hp := vacancyIsometryTotals_measurePreserving (restLift A hA).momentum.symm
  have hu : ∀ᵐ z ∂base, w z = J (u z) := PrivateRadix.curry_ae x a first hN hM v
  have hu' : ∀ᵐ z ∂base, w' z = J (u' z) := PrivateRadix.curry_ae x a first hN hM v'
  change w' = sectionRotate x a A hA M w
  apply Lp.ext
  filter_upwards [hu', hp.quasiMeasurePreserving.ae hu,
    sectionRotate_ae x a A hA u, sectionRotate_ae x a A hA w] with z hv' hv hrotN hrotM
  have he : u' z = sectionRotate x a A hA N u z :=
    congrArg (fun f : Sections x.H N => f z) h
  calc
    w' z = J (u' z) := hv'
    _ = J (internalRotate x a A hA N (u (P z))) := congrArg (fun t => J t) (he.trans hrotN)
    _ = internalRotate x a A hA M (J (u (P z))) := internal_rotate x a hN hM A hA _
    _ = internalRotate x a A hA M (w (P z)) :=
      congrArg (fun t => internalRotate x a A hA M t) hv.symm
    _ = sectionRotate x a A hA M w z := hrotM.symm

/-- Every travelling matrix element is invariant under simultaneous radix reindexing. -/
theorem travelling_matrix_element (v v' : State a c first N) (T : Op x.H) :
    ⟪curry x v, act N T (curry x v')⟫_ℂ =
      ⟪curry x (PrivateRadix.state a c first hN hM v),
        act M T (curry x (PrivateRadix.state a c first hN hM v'))⟫_ℂ := by
  let u : Sections x.H N := curry x v
  let u' : Sections x.H N := curry x v'
  let w : Sections x.H M := curry x (PrivateRadix.state a c first hN hM v)
  let w' : Sections x.H M := curry x (PrivateRadix.state a c first hN hM v')
  let J := PrivateRadix.internal x.H hN hM
  have hu : ∀ᵐ z ∂base, w z = J (u z) := PrivateRadix.curry_ae x a first hN hM v
  have hu' : ∀ᵐ z ∂base, w' z = J (u' z) := PrivateRadix.curry_ae x a first hN hM v'
  have hpoint : ∀ᵐ z ∂base, ⟪u z, act N T u' z⟫_ℂ = ⟪w z, act M T w' z⟫_ℂ := by
    filter_upwards [hu, hu', act_ae T u', act_ae T w'] with z hv hv' hactN hactM
    have hi : act M T w' z = J (act N T u' z) := by
      apply lp.ext
      funext j
      obtain ⟨i, rfl⟩ := (PrivateRadix.labels hN hM).surjective j
      let j := PrivateRadix.labels hN hM i
      have he : w' z j = u' z i :=
        (congrArg (fun t : (internal x.H M).E => t j) hv').trans
          (PrivateRadix.internal_apply x.H hN hM (u' z) i)
      calc
        act M T w' z j = T (w' z j) := hactM j
        _ = T (u' z i) := congrArg (fun t => T t) he
        _ = act N T u' z i := (hactN i).symm
        _ = J (act N T u' z) j := (PrivateRadix.internal_apply x.H hN hM _ i).symm
    calc
      ⟪u z, act N T u' z⟫_ℂ = ⟪J (u z), J (act N T u' z)⟫_ℂ := (J.inner_map_map _ _).symm
      _ = ⟪w z, act M T w' z⟫_ℂ :=
        congrArg₂ (fun s t : (internal x.H M).E => ⟪s, t⟫_ℂ) hv.symm hi.symm
  change ⟪u, act N T u'⟫_ℂ = ⟪w, act M T w'⟫_ℂ
  exact (L2.inner_def u _).trans ((integral_congr_ae hpoint).trans (L2.inner_def w _).symm)

end QG.Scalar.Binding.PrivateRadixRotation
