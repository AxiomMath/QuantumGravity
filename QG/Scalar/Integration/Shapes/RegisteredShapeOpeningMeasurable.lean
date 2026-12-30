import QG.Scalar.Integration.Shapes.RegisteredShapeOpeningColumn
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenMeasurable

/-! Recover fixed-vector opening measurability from the original release. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Witness
open QG.ScalarModel.BH.IdleLaw (key opens)
open QG.Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Binding.OccupiedStopped (StoppedRows)
open QG.Scalar.Barriers.ApertureCoherentLift (system_frozenOptical system_frozenOptical_onPair)
open QG.Scalar.Records (pairWith_adjoint swapLegs)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks.LineFlights

open private radius_pos from QG.Scalar.Integration.ClockLines.RegisteredLineFlights
open private freezeTag freezeTag_valid freezeTag_centre release_on_frozen unmodulate
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenMeasurable

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ}
    {F : Barrier} {sys : Canonical.BH.System w f J F}

/-- Freeze the installed release at the selected age and centre zero,
then recover the right optical action by slicing the original split. -/
theorem openingMeasurable_installed (a : Canonical.BH.Inputs sys) (rows : StoppedRows a)
    (k : Canonical.BH.IdleLaw.Live sys) (μ : Measure Front.Fine) :
    (installed a rows).openingMeasurable k.val μ := by
  intro z
  change AEStronglyMeasurable (fun p : ReleaseIndex => (installed a rows).openingGuard k.val p z)
    (μ.prod (volume : Measure Four))
  unfold openingGuard
  by_cases he : ∃ q : Front.Fine, key q.1 = k.val
  · obtain ⟨q, hq⟩ := he
    let j := k.val.1
    let hr := radius_pos j
    let age := opens k.val
    obtain ⟨U, hU, -⟩ := a.released.outputModulation (r j) hr (freezeTag k q)
      (freezeTag_valid k hq) q.2.2 age
    let placement := a.released.placement (r j)
    let R := placement.residual
    let G := (placement.travel j).regroup
    let W := a.released.releasedField (r j) hr 0 true
    let M : ReleaseIndex → ReleaseIndex := fun p => (p.1, age, 0)
    let X := R.right.pull (unitaryOp U.symm)
    let S := pairWith (swapLegs R) x.F.o
    let T := S.adjoint.comp (G.toContinuousLinearMap.adjoint.comp X)
    let E : Set ReleaseIndex := {p | key p.1.1 = k.val}
    have hm : Measurable M := measurable_fst.prodMk measurable_const
    have hKey : Measurable (fun p : ReleaseIndex => key p.1.1) :=
      (measurable_fst.comp measurable_fst.fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst.fst)).prodMk
          (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst.fst))))
    have hE : MeasurableSet E := hKey (measurableSet_singleton _)
    let : MeasurableSpace x.H.E := borel x.H.E
    let : BorelSpace x.H.E := ⟨rfl⟩
    have hW : AEStronglyMeasurable (fun p => W.fibre (M p) (R.pair x.F.o z))
        (μ.prod (volume : Measure Four)) :=
      (W.measurable.comp (hm.prodMk measurable_const)).aestronglyMeasurable
    apply ((T.continuous.comp_aestronglyMeasurable hW).indicator hE).congr
    apply ae_of_all
    intro p
    by_cases hp : key p.1.1 = k.val
    · simp only [Set.indicator_of_mem (show p ∈ E from hp), ite_eq_left hp]
      have hW' : W.fibre (M p) (R.pair x.F.o z) = _ :=
        release_on_frozen k hr hp U (by simpa only [freezeTag_centre] using hU) (R.pair x.F.o z)
      have hX : X (W.fibre (M p) (R.pair x.F.o z)) = system_frozenOptical a j p.1 (R.pair x.F.o z) := by
        rw [hW']
        exact unmodulate (a := a) k U _
      change S.adjoint (G.toContinuousLinearMap.adjoint (X (W.fibre (M p) (R.pair x.F.o z)))) =
        (installed a rows).openingRight j p.1 z
      rw [hX, system_frozenOptical_onPair]
      let v := a.released.frozen (Canonical.SpatialInput.oldLabel p.1) (a.released.incident.field.symm z)
      have hG : G.toContinuousLinearMap.adjoint (G (R.pair x.F.o v)) = R.pair x.F.o v :=
        DFunLike.congr_fun G.adjoint_comp_self _
      change S.adjoint (G.toContinuousLinearMap.adjoint (G (R.pair x.F.o v))) =
        (installed a rows).openingRight j p.1 z
      rw [hG]
      change (pairWith (swapLegs R) x.F.o).adjoint ((swapLegs R).pair v x.F.o) =
        (installed a rows).openingRight j p.1 z
      rw [pairWith_adjoint, QG.Boson.vacuum_unit, one_smul]
      exact (openingRight_installed a rows j k p.1 hp z).symm
    · simp only [Set.indicator_of_notMem (show p ∉ E from hp), ite_eq_right hp, zero_apply]
  · refine aestronglyMeasurable_zero.congr (ae_of_all _ fun p => ?_)
    have hp : key p.1.1 ≠ k.val := fun hp => he ⟨p.1, hp⟩
    simp only [ite_eq_right hp, zero_apply, Pi.zero_apply]

end QG.Scalar.Integration.RegisteredClockBlocks.LineFlights
