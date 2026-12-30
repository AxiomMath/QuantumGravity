import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumPlacement
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs
import QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent

/-! Rapid comparison to free translation in the two displaced laboratory frames. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base before)
open private graphBound_free_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A rapid comparison on every cofinal sequence of broad inputs gives both the broad
transport comparison and the joint-column expansion with zero correction. -/
theorem high_free_motion {c : Constants} {σ : Comparison completedHilbert} {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) {a g : ℕ → Amp}
    (U : ℕ → Unitary completedHilbert completedHilbert) (T : ℝ)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v : ℕ → completedHilbert.E,
      BroadInputs (base c) (L ∘ φ) R D v → ∀ k : ℕ, ∀ᶠ n in atTop,
        let entry := pulseLabFrame (before c σ) completedSectors (L (φ n)) (a (φ n))
        let exit := pulseLabFrame (before c σ) completedSectors (L (φ n)) (g (φ n))
        let moved : completedHilbert.E := ((entry.trans (U (φ n))).trans exit.symm) (v n)
        let free : completedHilbert.E := (base c).F.free T (v n)
        ‖moved - free‖ ≤ (L (φ n) ^ k)⁻¹ * D n) :
    BroadMotion (before c σ) completedSectors L a g U := by
  let x := before c σ
  let W (n : ℕ) : Unitary x.H x.H :=
    ((pulseLabFrame x completedSectors (L n) (a n)).trans (U n)).trans
      (pulseLabFrame x completedSectors (L n) (g n)).symm
  let V (_ : ℕ) : Unitary x.H x.H := translations x.F.charge c.hbar (-T, 0)
  have hF : x.F = completedSectors.fock c.hbar := rfl
  have hV (n : ℕ) (v : x.H.E) : V n v = x.F.free T v :=
    translations_time x.F T v
  constructor
  · refine ⟨V, BroadSteps.comparison (U := W) ?_⟩
    intro φ hφ R D v hv
    have hScale := hL.comp hφ
    constructor
    · intro m _ ξ hξ
      have hGrow := ((tendsto_rpow_atTop hξ).comp hScale).eventually_ge_atTop (2 : ℝ)
      filter_upwards [hv.2 m, hv.1, hGrow] with n hGraph hIn hGrow
      have hD : 0 ≤ D n := (norm_nonneg _).trans hIn.2.2
      have hR : 0 ≤ R n := zero_le_one.trans hIn.1
      rw [hV (φ n) (v n)]
      exact graphBound_mono_carry _ (graphBound_free_rare (x := x) T hGraph)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGrow hD) (pow_nonneg hR _))
    · intro ξ hξ
      filter_upwards [h φ hφ R D v hv 1, hScale.eventually_ge_atTop 1, hv.1]
        with n hErr hn hIn
      have hD : 0 ≤ D n := (norm_nonneg _).trans hIn.2.2
      have hRate : (L (φ n))⁻¹ ≤ L (φ n)^(-93/100+ξ : ℝ) * R n^(3/2 : ℝ) := by
        rw [← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans
          (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hn) _)
            (Real.one_le_rpow hIn.1 (by norm_num)))
      rw [hV (φ n) (v n)]
      exact hErr.trans (by simpa only [pow_one] using mul_le_mul_of_nonneg_right hRate hD)
  · change BroadVacuum x completedSectors L W
    obtain ⟨hForward, hBackward⟩ := broadWait_joint (x := x) completedSectors hF L T
    apply BroadVacuum.of_rapid (V := V) hL
      (fittedTangentAt_free (x := x) completedSectors hF T atTop) hForward hBackward
    intro v hv p _
    obtain ⟨k, hk⟩ := exists_nat_gt (p + 1)
    have hInputs := broad_joint_inputs c hL hv
    filter_upwards [h id tendsto_id (fun _ => 1) L v hInputs k, hL.eventually_ge_atTop 1]
      with n hErr hn
    rw [hV n (v n)]
    refine hErr.trans ?_
    change (L n ^ k)⁻¹ * L n ≤ _
    calc
      _ = L n ^ (-(k : ℝ) + 1) := by
        rw [Real.rpow_add (zero_lt_one.trans_le hn), Real.rpow_neg (zero_le_one.trans hn),
          Real.rpow_natCast, Real.rpow_one]
      _ ≤ L n ^ (-p) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end QG.Scalar.Fields
