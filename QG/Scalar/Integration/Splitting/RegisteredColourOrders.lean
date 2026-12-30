import QG.Scalar.Integration.Splitting.RegisteredOuterBands
import QG.Scalar.Integration.Splitting.RegisteredSplittingFactor
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Scalar.Scattering.Radial.RadialClipGraph

/-! Joint number and energy orders from the installed colour bounds. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering QG.Spectral
open Canonical.DS (jointPowers)
open Scattering.RadialRegistration (base)
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem jointPowers_of_clip {c : Constants} {x : Realized c} (V : Unitary x.H x.H)
    (energy : ∀ p, 0 ≤ p → PowerOrderOn x.F.energy V univ p p)
    (clip : ∀ r : ℕ, ∃ K ≥ (1 : ℝ), ∀ (L : ℕ) (v : x.H.E),
      let W := radialClip (radialNumber x) 0 L r
      ‖W (V v)‖ ≤ K * ‖W v‖) :
    jointPowers x.F V := by
  intro p hp
  let r := ⌈p⌉₊
  have hr : p ≤ (r : ℝ) := Nat.le_ceil p
  obtain ⟨K, hK, hClip⟩ := clip r
  obtain ⟨E, hE, hEnergy⟩ := energy p hp
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(r : ℝ), K + E, Nat.cast_nonneg _, add_pos_of_pos_of_nonneg hK₀ hE, ?_⟩
  intro v n e hn he
  obtain ⟨a', ha', ha'Norm⟩ := radialClip_graphBound (x := x) (r := r) (v := V v)
    (C := K * ‖n‖) fun L =>
      (hClip L v).trans (mul_le_mul_of_nonneg_left (radialClip_norm_le_of_graph hn L) hK₀.le)
  obtain ⟨a, ha, haNorm⟩ := powerMono (radialNumber_nonnegative x) hr ha'
  obtain ⟨e', he', he'Norm⟩ := powerMono (fockEnergy_nonnegative x.F) hr he
  obtain ⟨b, hb, hbNorm⟩ := hEnergy v (mem_univ v) e' he'
  refine ⟨a, b, ha, hb, ?_⟩
  calc
    ‖a‖ + ‖b‖ ≤ K * ‖n‖ + E * ‖e‖ :=
      add_le_add (haNorm.trans ha'Norm) (hbNorm.trans (mul_le_mul_of_nonneg_left he'Norm hE))
    _ ≤ (K + E) * (‖n‖ + ‖e‖) := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hK₀.le)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hE)

/-- The two-sided clipped number bounds and the outer energy transfer give
joint number and energy powers for the installed unitary and its inverse. -/
theorem OuterBands.joint_of_clip {c : Constants} {B : ℝ}
    {U : Unitary completedHilbert completedHilbert} (h : OuterBands c B 3 U)
    (clip : ∀ r : ℕ, ∃ K ≥ (1 : ℝ), ∀ (L : ℕ) (v : completedHilbert.E),
      let W := radialClip (radialNumber (base c)) 0 L r
      ‖W (U v)‖ ≤ K * ‖W v‖ ∧ ‖W (U.symm v)‖ ≤ K * ‖W v‖) :
    JointOrders (base c).F U := by
  have hTransfer (d : ℝ) (hd : 0 ≤ d) (v : completedHilbert.E)
      (hv : boundedEnergy (base c) d v) :
      boundedEnergy (base c) (3 * (1 + d)) (U v) ∧
        boundedEnergy (base c) (3 * (1 + d)) (U.symm v) :=
    h.transfer (1 + d) (by linarith) v (boundedEnergy_mono (by linarith) hv)
  have hThree : (1 : ℝ) ≤ 3 := by norm_num
  constructor
  · apply jointPowers_of_clip (x := base c) U
    · intro p hp
      exact affine hThree (fun d hd v hv => (hTransfer d hd v hv).1) hp
    · intro r
      obtain ⟨K, hK, hClip⟩ := clip r
      exact ⟨K, hK, fun L v => (hClip L v).1⟩
  · apply jointPowers_of_clip (x := base c) U.symm
    · intro p hp
      exact affine hThree (fun d hd v hv => (hTransfer d hd v hv).2) hp
    · intro r
      obtain ⟨K, hK, hClip⟩ := clip r
      exact ⟨K, hK, fun L v => (hClip L v).2⟩


end QG.Scalar.Integration.RegisteredSplitting
