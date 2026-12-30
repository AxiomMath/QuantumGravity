import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderProfiles
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPhysical
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitEntry
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFloor
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFloor

/-! The forward colour pair and incident position at the sheared physical entry. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Laboratory
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private newton_hit_centre_energy_floor from QG.Scalar.Laboratory.Newton.Probes.NewtonHitFloor
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1200000 in
/-- Near a fixed positive energy centre, the actual sheared input admits
the forward colour pair with a uniform floor and its matching incident position.
The order-323 label bound is supplied at the sheared input. -/
theorem newton_sheared_entry {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K H : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {W : Windows} {E : QG.Scalar.Integration.ScheduleInputs}
    {cost rate : ℕ → ℝ} {D : Bool → NewtonLocalGroup c} {A : Shear c}
    (supply : NewtonOrderProfiles c H W rate 320 323)
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    (fitted : NewtonHitFitted s visible first stage K near D A)
    {target : Amp} (ht : X 2 target) (hpos : 0 < normAmp target)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ b > (0:ℝ), ∃ U > (0:ℝ), ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {g : Amp}, Amplitude g →
      (∀ j, Amplitude (weightAmp (labelWeight j) g)) → X 2 (toEnergy c g) →
      xNorm 2 (toEnergy c g - target) ≤ ρ →
      let x := responseLargeKickCenterLabel A hL g
      normAmp (weightAmp (labelWeight 323) x) ≤ R →
      let θ : ℝ := 1/(64*320)
      ∃ y : Amp, Amplitude y ∧ (∀ j, Amplitude (weightAmp (labelWeight j) y)) ∧
        normAmp (weightAmp (labelWeight 323) y) ≤ R+2 ∧
        xNorm 2 (toEnergy c y - newtonStrongCentre c target) ≤ ε ∧
        NewtonColourPair c s visible stage K H near false b L 320
          ((1+L^θ)^(320:ℝ)) (((1+L^θ)^(320:ℝ))*L^(1/64:ℝ)) x y ∧
        normAmp (toEnergy c x)^2 ≤ U ∧
        (pairAmp x (weightAmp (fun k => c.hbar * ‖k‖ + 1) x)).re + 1 ≤ U ∧
        ∀ v, (completedSectors.jointEnergy c.hbar 1).P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
          NewtonRayPosition c s visible first stage K near D L x v := by
  obtain ⟨htSheared, hposSheared⟩ := newton_shear_positive c ht hpos
  obtain ⟨r, hr, pairs⟩ := supply.pair arcs windows (by norm_num) (by decide)
    htSheared hposSheared hR hε
  obtain ⟨δ, hδ, stable⟩ := newton_shear_stable c A.cut ht hr
  obtain ⟨b₀, hb₀, ηFloor, hηFloor, floor⟩ := newton_hit_centre_energy_floor A ht hpos
  obtain ⟨η, hη, detector⟩ := fitted target ht hpos
  obtain ⟨U, hU, load⟩ := newton_turn_load c hR.le
  let b := b₀ / 4
  have hb : 0 < b := div_pos hb₀ (by norm_num)
  let ρ := min δ (min ηFloor η)
  let R' := max 1 R
  have hp : (17:ℝ) ≤ 320 := by norm_num
  refine ⟨b, hb, U, hU, ρ, lt_min hδ (lt_min hηFloor hη), ?_⟩
  filter_upwards [pairs, stable, detector (R := R') hU hb (le_max_left _ _),
    eventually_ge_atTop (1:ℝ), newton_turn_prices hp hε]
    with L pairAtL stableAtL detectorAtL hL₁ prices
  intro hL g hg hgW hgEnergy hNear x h323 θ
  obtain ⟨hx, _, hxW, _⟩ := newtonFittedCenter_amplitudes A hL hg hgW
  obtain ⟨_, _, hxMasked⟩ := newton_shear_physical A hL hg hgW
  have hxDiff : toEnergy c x - newtonStrongCentre c target =ᵐ[volume]
      newtonMaskedCentre c A.cut L (toEnergy c g) - newtonStrongCentre c target :=
    hxMasked.mono fun k hk => by
      change toEnergy c x k = _ at hk
      simp only [Pi.sub_apply, hk]
  have hxNear : xNorm 2 (toEnergy c x - newtonStrongCentre c target) ≤ r :=
    (xNorm_congr hxDiff).trans_le (stableAtL hgEnergy (hNear.trans (min_le_left _ _)))
  obtain ⟨y, hy, hyW, hySize, hyNear, pair⟩ := pairAtL hx hxW h323 hxNear false
  have hL₆₄ : 0 < L^(1/64:ℝ) := Real.rpow_pos_of_pos hL _
  have hPrice : (1+L^θ)^(320:ℝ) * L^(1/64:ℝ) ≤ L^(1/4:ℝ) :=
    (prices hL₆₄ hL₆₄ hL₆₄ le_rfl le_rfl le_rfl).1
  have pair₀ := pair (show 0 ≤ (1+L^θ)^(320:ℝ) by positivity) hPrice
  have hFloor := floor hL hg hgEnergy (hNear.trans ((min_le_right _ _).trans (min_le_left _ _)))
    pair₀.endpoints.1
  have forwardPair := pair₀.floor hL hb₀ (Or.inl hFloor)
  obtain ⟨_, _, hxEnergy, hLower, hInput⟩ := newton_ray_incident hL₁ hp hPrice forwardPair
  have hx₁ := (newton_lower_label (by decide : 1 ≤ 323) hx (hxW 323)).2.trans h323
  obtain ⟨hMean, hUpper⟩ := load hx hxW hx₁
  have hx₆₅ := (newton_lower_label (by decide : 65 ≤ 323) hx (hxW 323)).2.trans h323
  have h65Price : normAmp (weightAmp (labelWeight 65) x) ≤ R' * L^(1/4:ℝ) :=
    (hx₆₅.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (hR.le.trans (le_max_right _ _)) (Real.one_le_rpow hL₁ (by norm_num)))
  refine ⟨y, hy, hyW, hySize, hyNear, forwardPair, hUpper, hMean, ?_⟩
  intro v hv hvN
  obtain ⟨hv', hvGraph⟩ := hInput hv hvN
  exact detectorAtL hL hg hgEnergy
    (hNear.trans ((min_le_right _ _).trans (min_le_right _ _))) hx hxW hxEnergy
    h65Price hMean hLower hUpper v hv' hvN hvGraph

end QG.Scalar.Fields
