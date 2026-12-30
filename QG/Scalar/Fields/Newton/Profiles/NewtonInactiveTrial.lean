import QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial
import QG.Spectral.Core
import QG.Spectral.Transport

/-! The inactive part of the registered trial graph has the free charge. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral Canonical Canonical.RadialDelay
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision

set_option autoImplicit false

private theorem trial_active_commute {H : Hilbert} {E : Spectrum H}
    {C : ℕ → Op H} {r ζ : ℝ} (S : TrialShellBounds E C r ζ)
    {P : Op H} (hP : IsSelfAdjoint P) (hC : ∀ j, C j * P = C j) (j : ℕ) :
    Commute (C j) P := by
  have hLeft : P * C j = C j := by
    simpa only [star_mul, hP.star_eq, (S.symmetric j).star_eq] using congrArg star (hC j)
  exact (hC j).trans hLeft.symm

/-- The active support of the self-adjoint shell terms gives an active
trial graph column. On the complementary input the shell sum vanishes,
and the registered joint resolution has the original free graph value. -/
theorem newton_inactive_trial {c : Constants} {x : Realized c}
    {M : UpperMesh} {ϑ : LogMass.Cutoff} {d : Design c M} {V : CellReserve.Data x M ϑ}
    {r ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower}
    {S : TrialShellBounds x.F.energy C r ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A S)
    (hC : ∀ j, C j * A.active = C j) {v w : x.H.E} (hv : Graph S.operator v w) :
    ∃ y, Graph S.operator (A.active v) y ∧
      Graph (T.joint.mult fun p => (p.1 : ℂ)) (v - A.active v) (w - y) := by
  let Q := 1 - A.active
  let E := x.F.energy
  let u : E.operator.domain := ⟨v, hv.choose⟩
  let z := Q (E.operator u)
  have hFree : Graph E.operator v (E.operator u) := ⟨u.property, rfl⟩
  have hQE (U : Set ℝ) (hU : MeasurableSet U) : Commute Q (E.P U) := by
    change Commute (1 - A.active) (x.F.energy.P U)
    rw [x.F.totalEnergy U hU]
    exact (Commute.one_left _).sub_left (active_commutes_charge x A (measurable_fst hU))
  have hFreeInactive : Graph E.operator (Q v) z := by
    change Graph (E.mult freq) _ _ at hFree ⊢
    rw [graphCuts E freqMeas] at hFree ⊢
    apply ((Q.continuous.tendsto _).comp hFree).congr
    intro n
    exact DFunLike.congr_fun (bounded_commutes_of_events E Q hQE (cutBB freqMeas n)).eq v
  have hShellZero (j : ℕ) : C j (Q v) = 0 := by
    have h : C j * Q = 0 := by
      change C j * (1 - A.active) = 0
      rw [mul_sub, mul_one, hC j, sub_self]
    exact DFunLike.congr_fun h v
  have hTrialInactive : Graph S.operator (Q v) z := by
    let u₀ : E.operator.domain := ⟨Q v, hFreeInactive.choose⟩
    have hInteraction : S.interaction u₀ = 0 := by
      change (∑' j, C j (Q v)) = 0
      simp only [hShellZero, tsum_zero]
    refine ⟨hFreeInactive.choose, ?_⟩
    change E.operator u₀ + S.interaction u₀ = z
    rw [hInteraction, add_zero]
    exact hFreeInactive.choose_spec
  have hActive : Graph S.operator (A.active v) (w - z) := by
    simpa only [Q, sub_apply, one_apply_eq_self, sub_sub_cancel] using graphSub hv hTrialInactive
  refine ⟨w - z, hActive, ?_⟩
  let X := T.joint
  let B := x.F.charge
  have hQ : IsStarProjection Q :=
    (show IsStarProjection A.active from ⟨A.projection.2, A.projection.1⟩).one_sub
  have hFix : Q (Q v) = Q v := DFunLike.congr_fun hQ.isIdempotentElem.eq v
  have hEvents (U : Set Four) (hU : MeasurableSet U) : X.P U (Q v) = B.P U (Q v) := by
    have h := DFunLike.congr_fun (T.outside U hU) (Q v)
    change X.P U (Q (Q v)) = B.P U (Q (Q v)) at h
    simpa only [hFix] using h
  obtain ⟨hLaw, hEval⟩ := cyclicMatch (fromSpectral X) ((fromSpectral B).repr (Q v))
    (fun U hU => (hEvents U hU).trans ((fromSpectral B).indicator hU (Q v)).symm)
  let e : Four → ℂ := fun p => p.1
  have he : Measurable e := measurable_fst.complex_ofReal
  have hCharge : Graph (B.mult e) (Q v) z := (energyGraph x.F (Q v) z).mp hFreeInactive
  obtain ⟨hDomain, hValue⟩ := (graphSpectral B he).mp hCharge
  rw [sub_sub_cancel]
  change Graph (X.mult e) (Q v) z
  have hLaw' : X.law (Q v) = B.law (Q v) := hLaw
  exact (graphSpectral X he).mpr ⟨hLaw'.symm ▸ hDomain, (hEval e).trans hValue⟩

end QG.Scalar.Fields
