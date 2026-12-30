import QG.Scalar.Scattering.DatedPackets.DatedShiftMiss
import QG.Scalar.Scattering.Collision.Generators.FastTrialWindow

/-! At small positive dilations, every free date of a hard trial misses the
range of the gated raising operator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.HardShift

open private fastTrial_total_upper from QG.Scalar.Scattering.Collision.Generators.FastTrialWindow
open private inject_waveSupported trialWaveSupport_at trialWaveSupport_off
  from QG.Scalar.Scattering.Collision.Generators.FullHardStationary

/-- The gated adjoint annihilates the free hard trials for every allowed
gate and free date, on one common interval of small dilations. -/
theorem late_trial_miss {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {P : Set (Shell n)} (hn : 2 ≤ n) (hP : IsCompact P)
    {δ : ℝ} (hδ : 0 < δ) (hleg : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u, supported P u → Ordered (cartesian c u) →
      ∀ {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) (t : ℝ),
        (hardShiftGatedRaising hB hb).adjoint (x.F.free t (p.trial a u)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨D₀, hD₀⟩ := fastTrial_total_upper hP
  let D := max 1 D₀
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), D * (a * D / c.mass)^4 < δ := by
    have hc : Continuous (fun a : ℝ => D * (a * D / c.mass)^4) := by fun_prop
    exact hc.continuousAt.eventually_lt_const (by simpa using hδ)
  filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with a ha haSmall
  intro u hu hou B hB hb t
  have haPos : 0 < a := ha
  have hRadius : (a * D) * (a * D / c.mass)^4 < a * δ := by
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left haSmall haPos
  have hu' := supported_rescale hu haPos
  have hou' := ordered_rescale c a haPos u hou
  have hEnergy : boundedEnergy x (a * D) (p.trial a u) := by
    refine inject_boundedEnergy p hu' hou' (a * D) ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [total_smul a haPos.le]
    exact mul_le_mul_of_nonneg_left ((hD₀ k hk).trans (le_max_right _ _)) haPos.le
  have hWave := inject_waveSupported p hu' hou'
  refine datedShift_adjoint_miss hB hb (mul_pos haPos hD) hEnergy ?_ t
  intro l
  have hw := hWave l
  by_cases hl : l = 2 + m
  · subst l
    rw [trialWaveSupport_at] at hw
    refine hw.mono fun k hk hnonzero j => ?_
    obtain ⟨σ, hσ⟩ := hk hnonzero
    obtain ⟨q, hq, he⟩ := hσ
    have hj := congrFun he (σ.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply] at hj
    calc
      _ < a * δ := hRadius
      _ ≤ ‖a • q (σ.symm j)‖ := by
        rw [norm_smul, Real.norm_of_nonneg haPos.le]
        exact mul_le_mul_of_nonneg_left (hleg q hq _) haPos.le
      _ = ‖c.hbar • k j‖ := congrArg norm hj
  · rw [trialWaveSupport_off c _ hl] at hw
    exact hw.mono fun _ hk hnonzero => (hk hnonzero).elim

end QG.Scalar.Scattering
