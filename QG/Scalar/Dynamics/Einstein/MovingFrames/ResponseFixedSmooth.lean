import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxImplicitContraction
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! `sp:II:dy:charge-fit`. The quadratic integral equation for a full signed colour path
contracts near the actual small solution. -/

noncomputable section

open Filter Metric
open scoped Topology NNReal ContDiff

namespace QG.Scalar.Dynamics.Einstein

open QG.Scalar.Geometry.AuxiliaryPrice

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem response_quadratic_difference (B : E →L[ℝ] E →L[ℝ] E) {a b : E}
    (ha : 4 * ‖B‖ * ‖a‖ ≤ 1) (hb : 4 * ‖B‖ * ‖b‖ ≤ 1) :
    ‖B a a - B b b‖ ≤ 1 / 2 * ‖a - b‖ := by
  have he : B a a - B b b = B a (a-b) + B (a-b) b := by
    rw [map_sub, map_sub, sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖B‖ * ‖a‖ * ‖a-b‖ + ‖B‖ * ‖a-b‖ * ‖b‖ :=
      (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ ..) (B.le_opNorm₂ ..))
    _ = (‖B‖ * ‖a‖ + ‖B‖ * ‖b‖) * ‖a-b‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ha,hb]) (norm_nonneg _)

theorem response_fixed_smooth [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) {x z : ℝ → E} {u : ℝ}
    (hx : ContDiffAt ℝ 3 x u)
    (he : ∀ᶠ t in 𝓝 u, z t = x t + B (z t) (z t))
    (hs : ∀ᶠ t in 𝓝 u, 4 * ‖B‖ * ‖z t‖ < 1) : ContDiffAt ℝ 3 z u := by
  have hz : ContinuousAt z u := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := (tendsto_iff_dist_tendsto_zero.mp hx.continuousAt.tendsto).const_mul 2
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (by simpa using h)
    filter_upwards [he,hs] with t ht hsmall
    rw [dist_eq_norm,dist_eq_norm]
    have hdiff : z t - z u = x t - x u + (B (z t) (z t) - B (z u) (z u)) := by
      conv_lhs =>
        lhs
        rw [ht]
      conv_lhs =>
        rhs
        rw [he.self_of_nhds]
      abel
    have hbound := (congrArg norm hdiff).le.trans (norm_add_le _ _)
    linarith only [hbound,response_quadratic_difference B hsmall.le hs.self_of_nhds.le]
  have hopen : ∀ᶠ a in 𝓝 (z u), 4 * ‖B‖ * ‖a‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually
      (gt_mem_nhds hs.self_of_nhds)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hopen
  let T (p : ℝ × E) := x p.1 + B p.2 p.2
  have hT : ContDiffAt ℝ 3 T (u, z u) :=
    (hx.comp (u,z u) contDiffAt_fst).add
      ((B.contDiff.contDiffAt.comp (u,z u) contDiffAt_snd).clm_apply contDiffAt_snd)
  apply contDiffAt_of_localContractingFixedPoint (by decide : (3 : ℕ∞ω) ≠ 0)
    (q := 1/2) (by norm_num) hr hT _ hz (he.mono fun _ h => h.symm)
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  simp only [T,dist_eq_norm,add_sub_add_left_eq_sub,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact response_quadratic_difference B (hball ha).le (hball hb).le

end QG.Scalar.Dynamics.Einstein
