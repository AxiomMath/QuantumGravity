import QG.Scalar.Integration.Splitting.RegisteredSplittingOrders
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryPowers
import QG.Scalar.Scattering.Delay.DelayPulsePowers

/-! The sharp shifted powers on the two actual colour flows supply both
ordinary graphs and both joint graphs. The outer map and placement
can be estimated independently by their affine support bounds. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open Canonical.DS (jointPowers)
open QG.Spectral (powerZero)
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {c : Constants}

private theorem control {E : Spectrum H} {U : Unitary H H}
    (h : ∀ p, 0 ≤ p → PowerOrderOn E U univ p p) : ScalarModel.GraphControl E U := by
  intro p hp
  obtain ⟨K, _, hK⟩ := h p hp
  refine ⟨p, max 1 K, hp, zero_lt_one.trans_le (le_max_left _ _), fun v => ?_⟩
  obtain ⟨z, hz, hb⟩ := hK v (mem_univ _) _ ⟨v.property, rfl⟩
  exact ⟨z, hz, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

private theorem joint {h : ℝ} {F : Fock H h} {U : Unitary H H}
    (hN : ∀ p, 0 ≤ p → PowerOrderOn F.number U univ p p)
    (hE : ∀ p, 0 ≤ p → PowerOrderOn F.energy U univ p p) : jointPowers F U := by
  intro p hp
  obtain ⟨B, _, hn⟩ := hN p hp
  obtain ⟨C, _, he⟩ := hE p hp
  let K := max 1 (max B C)
  refine ⟨p, K, hp, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro v n e h₁ h₂
  obtain ⟨a, ha, hna⟩ := hn v (mem_univ _) n h₁
  obtain ⟨b, hb, heb⟩ := he v (mem_univ _) e h₂
  have hB : B ≤ K := (le_max_left B C).trans (le_max_right _ _)
  have hC : C ≤ K := (le_max_right B C).trans (le_max_right _ _)
  refine ⟨a, b, ha, hb, ?_⟩
  rw [mul_add]
  exact add_le_add (hna.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
    (heb.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))

theorem affine {x : Realized c} {U : Unitary x.H x.H} {K : ℝ} (hK : 1 ≤ K)
    (hU : ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v → boundedEnergy x (K*(1+D)) (U v))
    {p : ℝ} (hp : 0 ≤ p) : PowerOrderOn x.F.energy U univ p p := by
  rcases hp.eq_or_lt with rfl | hp
  · refine ⟨1, zero_le_one, fun v _ w hw => ⟨U v, (powerZero _ _ _).mpr rfl, ?_⟩⟩
    rw [← (powerZero _ _ _).mp hw, U.norm_map, one_mul]
  exact ⟨(1+K)^p, Real.rpow_nonneg (by linarith) _,
    fun _ _ _ hw => graphBound_of_boundedEnergy U hK hU p hp hw⟩

variable {N : ℕ} {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (T : Scheduled W j₀ w) (hd : 25 ≤ w.d) (C : WickVertexCubeFamily N)
    {Z : Unitary completedHilbert completedHilbert}
    (hZ : w.Rotation C (ramp c) (profile c) completedSectors Z)

include T hd hZ in
theorem jointGraphs : jointPowers (completedSectors.fock c.hbar) Z ∧ jointPowers (completedSectors.fock c.hbar) Z.symm :=
  ⟨joint (fun _ hp => (number T hd C completedSectors hZ hp).1)
      (fun _ hp => (energy T hd C completedSectors hZ hp).1),
    joint (fun _ hp => (number T hd C completedSectors hZ hp).2)
      (fun _ hp => (energy T hd C completedSectors hZ hp).2)⟩

/-- The chronological local splitting on the completed carrier. -/
def factor (T : Scheduled W j₀ w) (hd : 25 ≤ w.d) (C : WickVertexCubeFamily N)
    (hZ : w.Rotation C (ramp c) (profile c) completedSectors Z)
    (he : (elementaryBoundary c).boundary.symmetry.equivariant Z) :
    FactorMap (elementaryBoundary c) where
  map := Z
  symmetry := he
  forward := control fun _ hp => (energy T hd C completedSectors hZ hp).1
  backward := control fun _ hp => (energy T hd C completedSectors hZ hp).2

include T hd hZ in
theorem regularJoint (Q : FactorMap (elementaryBoundary c))
    (hq : jointPowers (completedSectors.fock c.hbar) Q.map ∧ jointPowers (completedSectors.fock c.hbar) Q.map.symm) :
    jointPowers (completedSectors.fock c.hbar) (Z.trans Q.map) ∧ jointPowers (completedSectors.fock c.hbar) (Z.trans Q.map).symm := by
  obtain ⟨hf, hb⟩ := jointGraphs T hd C hZ
  exact ⟨jointPowers_trans hf hq.1, jointPowers_trans hq.2 hb⟩

include T hd hZ in
theorem regularEnergy (Q : FactorMap (elementaryBoundary c)) {p : ℝ} (hp : 0 ≤ p)
    (hq : PowerOrderOn (completedSectors.fock c.hbar).energy Q.map.symm univ p p) :
    PowerOrderOn (completedSectors.fock c.hbar).energy (Z.trans Q.map).symm univ p p :=
  powerOrder_trans hq (energy T hd C completedSectors hZ hp).2

end QG.Scalar.Integration.RegisteredSplitting
