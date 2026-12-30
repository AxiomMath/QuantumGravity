import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredUpper
import QG.Spectral.Transport

/-! The pulse difference lies outside the active fitted region. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical Canonical.RadialDelay QG.Spectral

set_option autoImplicit false

/-- For the pulse difference, the fitted time coordinate has the same
graph value as the free energy. -/
theorem newton_pulse_outside {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}
    (R : RadialProduct.Data pack collision F) (u y : x.H.E) :
    let d := R.pulse.apply u - u
    Graph x.F.energy.operator d y →
      Graph (R.upper.fit.flat.mult fun p => (p.1 : ℂ)) d y := by
  intro d hy
  let P := R.upper.fit.region.active
  let A := R.upper.fit.flat
  let B := x.F.charge
  have hFix (v : x.H.E) : R.pulse.apply (P v) = P v := by
    apply rareReturn_outgoing_pulse_fixes_off_windows R.pulse
    intro n
    filter_upwards [R.upper.fit.region.wave n v] with k hk hWin
    change x.F.wave n (R.upper.fit.region.active v) k = 0
    rw [hk]
    apply ite_eq_right
    rintro ⟨i, _, hi⟩
    exact hi.1 hWin
  have hSymm (v w : x.H.E) : ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp R.upper.fit.region.projection.1) v w
  have hOutside : P d = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [← hSymm v d, inner_zero_right]
    change ⟪P v, R.pulse.apply u - u⟫_ℂ = 0
    have hInner : ⟪P v, R.pulse.apply u⟫_ℂ = ⟪P v, u⟫_ℂ := calc
      _ = ⟪R.pulse.apply (P v), R.pulse.apply u⟫_ℂ :=
        congrArg (fun w : x.H.E => ⟪w, R.pulse.apply u⟫_ℂ) (hFix v).symm
      _ = _ := R.pulse.apply.inner_map_map _ _
    rw [inner_sub_right, hInner, sub_self]
  have hComplement : (1 - P) d = d := by
    simp only [sub_apply, one_apply_eq_self, hOutside, sub_zero]
  have hProjections (D : Set Four) (hD : MeasurableSet D) : A.P D d = B.P D d := by
    have h := DFunLike.congr_fun (R.upper.fit.outside D hD) d
    change A.P D ((1 - P) d) = B.P D ((1 - P) d) at h
    simpa only [hComplement] using h
  obtain ⟨hLaw, hEval⟩ := cyclicMatch (fromSpectral A) ((fromSpectral B).repr d)
    (fun D hD => by
      change A.P D d = (fromSpectral B).eval (ind D) d
      exact (hProjections D hD).trans ((fromSpectral B).indicator hD d).symm)
  let e (p : Four) : ℂ := p.1
  have he : Measurable e := measurable_fst.complex_ofReal
  have hy' : Graph (B.mult e) d y := (energyGraph x.F d y).mp hy
  obtain ⟨hMem, hValue⟩ := (graphSpectral B he).mp hy'
  refine (graphSpectral A he).mpr ⟨?_, (hEval e).trans hValue⟩
  change MemLp e 2 ((fromSpectral A).law d)
  rw [hLaw]
  exact hMem

end QG.Scalar.Fields
