import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Spectral.Translations

/-! The fixed rounded radial clock and its exact spectral error. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open Canonical.RadialDelay (UpperMesh)
open private boundedSub from QG.Spectral.Continuous

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem broad_forward_comp_borel {X : Type} [MeasurableSpace X]
    (c : Constants) (t : ℝ) {e : X → ℝ} (he : Measurable e) :
    IsBoundedBorel (forward c.hbar t ∘ e) :=
  ⟨(forwardBB c.hbar t).1.comp he,1,fun p => (forwardNorm c.hbar t (e p)).le⟩

/-- Conjugate the fitted clock to the physical pulse frame, with each
upper-mesh cell read at its lower endpoint. -/
def broadRoundClock {H : Hilbert} (c : Constants) (M : UpperMesh)
    (A : Spectral H Four) (P : Unitary H H) (t : ℝ) : Unitary H H := by
  let e := Complex.re ∘ newtonCellEnergy c M ∘ newtonTrialEnergy
  have he : Measurable e := Complex.continuous_re.measurable.comp
    ((measurable_newtonCellEnergy c M).comp measurable_newtonTrialEnergy)
  refine (P.trans (unitaryPhase A (broad_forward_comp_borel c t he) ?_)).trans P.symm
  funext p
  change star (forward c.hbar t (e p)) * forward c.hbar t (e p) = (1 : ℂ)
  simpa only [starRingEnd_apply,forwardNorm,one_pow,Complex.ofReal_one] using
    Complex.conj_mul' (forward c.hbar t (e p))

/-- The clock is strongly continuous on every incident vector. -/
theorem broad_round_continuous {H : Hilbert} (c : Constants) (M : UpperMesh)
    (A : Spectral H Four) (P : Unitary H H) (v : H.E) :
    Continuous (fun t => broadRoundClock c M A P t v) := by
  let e := Complex.re ∘ newtonCellEnergy c M ∘ newtonTrialEnergy
  have he : Measurable e := Complex.continuous_re.measurable.comp
    ((measurable_newtonCellEnergy c M).comp measurable_newtonTrialEnergy)
  unfold broadRoundClock
  change Continuous (fun t => P.symm (A.bounded (forward c.hbar t ∘ e) (P v)))
  refine P.symm.continuous.comp (continuous_iff_continuousAt.mpr fun t => ?_)
  refine boundedTendsto A (fun s => broad_forward_comp_borel c s he)
    (broad_forward_comp_borel c t he) (P v) (C := 1) ?_ ?_
  · exact .of_forall fun s => ae_of_all _ fun p => (forwardNorm c.hbar s (e p)).le
  · refine ae_of_all _ fun p => ?_
    exact (show Continuous (fun s => forward c.hbar s (e p)) by unfold forward; fun_prop).tendsto t

/-- The norm of the clock error is the norm of the difference of the
two energy multipliers on the same radial column. -/
theorem broad_round_clock {c : Constants} {x : Realized c} {pack : Packets x}
    {B : CollisionData} {F : Factors x} (R : Canonical.RadialProduct.Data pack B F)
    (t : ℝ) (v : x.H.E) :
    let f := forward c.hbar t - (forward c.hbar t ∘ Complex.re ∘ newtonCellEnergy c R.M)
    ‖pulseRadialWait F t v - broadRoundClock c R.M R.upper.fit.flat R.pulse.apply t v‖ =
      ‖x.F.energy.bounded f (F.radial v)‖ := by
  intro f
  let g := forward c.hbar t ∘ Complex.re
  let C := newtonCellEnergy c R.M
  let P := R.pulse.apply
  let E := x.F.energy
  have hg := broad_forward_comp_borel c t Complex.continuous_re.measurable
  have hC := measurable_newtonCellEnergy c R.M
  have hTransport := transportBounded (newton_cell_transport R) hg (P v)
  rw [marginalBounded _ (hC.comp measurable_newtonTrialEnergy) hg,
    marginalBounded _ hC hg] at hTransport
  have hRound : F.radial (broadRoundClock c R.M R.upper.fit.flat P t v) =
      E.bounded (g ∘ C) (F.radial v) := by
    unfold broadRoundClock
    change F.radial (P.symm (R.upper.fit.flat.bounded (g ∘ C ∘ newtonTrialEnergy) (P v))) = _
    simpa only [P,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply] using hTransport
  rw [← F.radial.norm_map, map_sub, pulseRadialWait_apply,
    LinearIsometryEquiv.apply_symm_apply, hRound]
  change ‖E.bounded (forward c.hbar t) (F.radial v) - E.bounded (g ∘ C) (F.radial v)‖ =
    ‖E.bounded (forward c.hbar t - g ∘ C) (F.radial v)‖
  have hRounded : IsBoundedBorel (g ∘ C) :=
    broad_forward_comp_borel c t (Complex.continuous_re.measurable.comp hC)
  exact congrArg norm (boundedSub E (forwardBB c.hbar t) hRounded (F.radial v)).symm

end QG.Scalar.Dynamics.Radiation
