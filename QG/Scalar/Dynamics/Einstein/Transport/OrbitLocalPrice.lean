import QG.Scalar.Dynamics.Einstein.Transport.OrbitPreparation
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPricePair
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalPrice

/-! Both local colours are priced on the exact propagators. The
second path starts after the first has run for the full physical time. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open ScalarModel.BH Witness Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord nearTest)
open MeasureTheory
set_option maxRecDepth 4096
open private broadLocalStep from QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalPrice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "τ" => (-1/c.hbar:ℝ)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {F : Bool → NewtonLocalGroup c} {A : ℕ → Set RealFrameAmbient}
    {V U : Bool → Auto} {L : ℕ → ℝ} {x : ℕ → Amp}

theorem OrbitPreparation.local_price {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    (prepared : OrbitPreparation Y F s near A)
    (installed : BroadPositioned Y F s near P V U)
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hLarge : BroadFrequencyLarge W L x) (hM : BroadOnMenu c A L x)
    (hd : ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (x n))^2
      L n^(99/100:ℝ) ≤ d ∧ d ≤ L n) (rot : NewtonLocalRotation Z F) :
    RotationPrice c L (broadFrameLabel c L x)
      (fun _ u => let inner : completedHilbert.E := Z.inner.map u
        ‖inner - V true (V false u)‖) := by
  have one (i : Bool) :
      RotationPrice c L (broadFrameLabel c L x) (fun _ => broadLocalStep F V i) := by
    intro v hv p hp
    have inputs := broad_joint_inputs c hL hv
    filter_upwards [hL.eventually (installed.2 (p+1) (by positivity)),hd,
      prepared (p+1+45) (by positivity) hL hx hLarge hM inputs,hL.eventually_gt_atTop 0]
      with n gates bounds ready hl
    let u := pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
    let y := if i then (F false).flow τ u else u
    have step := ((gates bounds.1 bounds.2).1 i).exact_path (F i).stone (x := y)
      (D := L n) le_rfl (by
        intro r hr
        have htime : |τ*r| ≤ c.hbar⁻¹ := by
          rw [abs_mul,abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div,abs_of_nonneg hr.1]
          exact mul_le_of_le_one_right (inv_nonneg.mpr c.quantum.le) hr.2
        exact ready.1 bounds.1 bounds.2 i _ htime)
    rw [ite_eq_left rfl,add_zero,← Real.rpow_add_one hl.ne',show -(p+1)+1 = -p by ring] at step
    exact step
  refine RotationPrice.triangle hL (one false) (one true) ?_
  intro n u
  rw [rot.1]
  change ‖(F true).flow τ ((F false).flow τ u) - V true (V false u)‖ ≤ _
  rw [norm_sub_rev]
  have hEq : ‖V true (V false u) - V true ((F false).flow τ u)‖ = broadLocalStep F V false u := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    rfl
  exact (norm_sub_le_norm_sub_add_norm_sub _ (V true ((F false).flow τ u)) _).trans
    (add_le_add hEq.le le_rfl)

end QG.Scalar.Dynamics.Einstein
