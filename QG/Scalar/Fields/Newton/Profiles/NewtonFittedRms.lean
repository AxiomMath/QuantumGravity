import QG.Scalar.Fields.Newton.Cubic.NewtonInitialJointRate
import QG.Scalar.Fields.Newton.Profiles.NewtonRadialRms
import QG.Scalar.Fields.Newton.Profiles.NewtonRestFlightRate

/-! Transfer the two temporal turns through the actual radial product. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (ShortSignedEntrance)

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A signed temporal comparison on projected incident vectors implies
the commuting field reading at the same date on the original launch. -/
theorem newton_fitted_rms {c : Constants} {x : Realized c} {F : Factors x}
    {pack : Packets x} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data pack collision F)
    (hF : Assigned x F) (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x)
    (e : Canonical.Background x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    {z h : Label} {t : ℝ} {T : History → Tangent} {ρ τ : ℝ}
    (he : ShortSignedEntrance e T z ρ τ) (ht : |t| ≤ τ) (hc : commutingShift h = 0)
    (hz : 0 < normAmp (energyData c z)) (hz₀ : momentum3 z = 0)
    (temporal : ∀ η > (0:ℝ), ∃ θ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let E := S.jointEnergy c.hbar 1
      let G := newtonRegularFrame F A S hL
      ∀ u v, ‖u‖ ≤ 1 → E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
        ‖u - G (amplitude c.hbar z) v‖ ≤ L⁻¹ →
        ∃ (Y : Amp) (v' : x.H.E),
          X 6 Y ∧ Amplitude (toAmp c Y) ∧ xNorm 6 (Y - e.flow (energyData c z) t) ≤ η ∧
          (S.fock c.hbar).energy.graphBound 4 v' (L^(1/4:ℝ)) ∧
          (let f := responseLargeKickCenterLabel A hL (toAmp c Y)
           Amplitude (weightAmp (labelWeight 6) f) ∧
             normAmp (weightAmp (labelWeight 6) f) ≤ L^(1/4:ℝ)) ∧
          ‖R.upper.fit.flat.bounded (fun p => forward c.hbar (L*t) p.1) (R.pulse.apply u) -
            R.pulse.apply (G (toAmp c Y) v')‖ ≤ 7 * L^(-59/64:ℝ)) :
    ∀ ε > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      rms (w.Φ (responseProbe L (amplitude c.hbar h)))
        (x.wait (L*t) (launch w z L))
        (ell c (amplitude c.hbar h) (e.flow (energyData c z) t)) ε := by
  apply newton_radial_rms hF ho w e A S B hx hp hl he ht hc
  intro η hη
  obtain ⟨θ,hθ,compare⟩ := temporal η hη
  have rest := newton_rest_flight_rate R hF ho w e A S B hx hp hl hz hz₀ he
  have absorb := (tendsto_rpow_atTop (by norm_num : 0 < (1/64:ℝ))).eventually_ge_atTop 8
  filter_upwards [compare, rest, newton_initial_joint_rate F A S B z hθ, absorb]
    with L step flight start large hL
  let u := newtonParticleEntry F A S B L z S.vac
  have hu : ‖u‖ ≤ 1 := by simp only [u, LinearIsometryEquiv.norm_map, S.vac_norm, le_rfl]
  obtain ⟨v,hcut,hv,initial⟩ := start hL
  obtain ⟨Y,v',hY,hA,hfit,hG,hW,hstep⟩ := step hL u v hu hcut hv initial
  refine ⟨Y,v',hY,hA,hfit,hG,hW,?_⟩
  let U := R.pulse.apply.symm.trans F.radial
  rw [← U.norm_map, map_sub, show ∀ v, U (R.pulse.apply v) = F.radial v from
    fun _ => by rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]] at hstep
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (flight t ht) hstep).trans ?_)
  calc
    _ = 8 * L^(-59/64:ℝ) := by ring
    _ ≤ L^(1/64:ℝ) * L^(-59/64:ℝ) :=
      mul_le_mul_of_nonneg_right large (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

end QG.Scalar.Fields
