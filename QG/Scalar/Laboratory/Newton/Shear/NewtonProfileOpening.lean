import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Laboratory.NewtonMomentumArcs
import QG.Scalar.Laboratory.Newton.Shear.NewtonProfileTurns

/-! The joint opening band at the momentum launch. The profile
expansions are required only on one forward pair from the exact
pulse, and the endpoint and its energy and label tests are derived. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Geometry (xNorm_zero)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The two scaled equations and masked columns needed for the opening.
The order precedes the rate tolerance. -/
def NewtonMomentumProfiles (c : Constants) (H : Bool → ℕ → ℕ → Op completedHilbert)
    (W : Windows) (rate : ℕ → ℝ) : Prop :=
  ∀ a : Test, HasCompactSupport a → a ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
    ∃ p ≥ (320:ℝ), ∀ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ L : ℝ in atTop, ∃ y : Amp,
      NewtonProfileTurns c H W rate C δ L p false (amplitude c.hbar (α • momentumPulse a)) y

/-- The first global pair pays the cost of the whole opening at a
single positive incident exponent, before specifying the accuracy. -/
theorem NewtonProfileArcs.opening {c : Constants} {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {W : Windows} {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}
    (arcs : NewtonProfileArcs c s visible stage K H near)
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    (input : NewtonMomentumProfiles c H W rate) :
    NewtonMomentumArcs c s visible stage K H near := by
  intro a ha hn
  filter_upwards [input a ha hn,newton_momentum_small c zero_lt_one hn] with α paths small z
  obtain ⟨p,hp,steps⟩ := paths
  have hp₀ : 0 < p := by linarith only [hp]
  let x := amplitude c.hbar z
  let R := normAmp (weightAmp (labelWeight 70) x) + 1
  have hr : normAmp (weightAmp (labelWeight 70) x) ≤ R := le_add_of_nonneg_right zero_le_one
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos
  have target : ∀ w ∈ ({energyData c z} : Set Amp), X 2 w ∧ 0 < normAmp w := by
    rintro w (rfl : w = _)
    exact ⟨Canonical.CarrierLabels.smoothLabels c z 2,small.2.2.1⟩
  obtain ⟨ρ,hρ,pair⟩ := arcs.turns windows target (isCompact_singleton.image_of_continuousOn
    (continuousOn_singleton _ _)) hR
  refine ⟨p,hp,1/(64*p),by positivity,?_⟩
  intro η hη
  obtain ⟨δ,hδ,use⟩ := pair η hη
  obtain ⟨C,hC,profiles⟩ := steps δ hδ
  filter_upwards [profiles,use hC,newton_turn_prices (by linarith only [hp] : 17 ≤ p) zero_lt_one,
    (tendsto_rpow_atTop (by norm_num : 0 < (1/2048:ℝ))).eventually_ge_atTop (4*R),
    eventually_ge_atTop (1:ℝ)] with L path ready price hBig hL
  obtain ⟨y,turns⟩ := path
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 0 < L^(1/64:ℝ) := Real.rpow_pos_of_pos hL₀ _
  have hOne : 1 ≤ L^(1/64:ℝ) := Real.one_le_rpow hL (by norm_num)
  have budget := (price hA zero_lt_one zero_lt_one le_rfl hOne hOne).1
  have initial : xNorm 2 (energyData c z - energyData c z) ≤ ρ := by
    rw [sub_self,xNorm_zero]
    exact hρ.le
  obtain ⟨hy,hw,_,_,dist,size,applyPair⟩ := ready (by linarith only [hp] : 46 ≤ p) hr
    ⟨energyData c z,mem_singleton _,initial⟩ turns
  exact ⟨y,dist,(newton_lower_label (Nat.zero_le _) hy (hw 70)).2.trans (size.trans hBig),
    applyPair (by positivity) budget le_rfl⟩

end QG.Scalar.Laboratory
