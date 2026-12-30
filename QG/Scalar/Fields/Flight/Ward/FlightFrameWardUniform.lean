import QG.Scalar.Fields.Slices.CompactSectionSmooth
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open Filter Set Asymptotics
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open scoped BoundedContinuousFunction

set_option autoImplicit false

theorem flight_frame_ward_uniform {Ξ : Type*} [TopologicalSpace Ξ] [DiscreteTopology Ξ]
    (f : Ξ → ℝ → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (f x))
    (h : ∀ n : ℕ, ∃ A ≥ (0:ℝ), ∀ x t, ‖iteratedDeriv n (f x) t‖ ≤ A) :
    ∃ F : ℝ → Ξ →ᵇ ℂ, ContDiff ℝ ∞ F ∧ ∀ t x, F t x = f x t := by
  choose A hA hBound using h
  let D (n : ℕ) (t : ℝ) : Ξ →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => iteratedDeriv n (f x) t) continuous_of_discreteTopology (A n) (fun x => hBound n x t)
  have hDeriv (n : ℕ) (x : Ξ) (t : ℝ) :
      HasDerivAt (iteratedDeriv n (f x)) (iteratedDeriv (n+1) (f x) t) t := by
    rw [iteratedDeriv_succ]
    exact ((hf x).differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n) t).hasDerivAt
  have hLip (n : ℕ) (x : Ξ) (t u : ℝ) :
      ‖iteratedDeriv (n+1) (f x) u - iteratedDeriv (n+1) (f x) t‖ ≤ A (n+2) * ‖u-t‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hDeriv (n+1) x v).hasDerivWithinAt) (fun v _ => hBound (n+2) x v)
      (mem_univ t) (mem_univ u)
  have hStep (n : ℕ) (t : ℝ) : HasDerivAt (D n) (D (n+1) t) t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
    intro ε hε
    have hDen : 0 < A (n+2) + 1 := add_pos_of_nonneg_of_pos (hA (n+2)) zero_lt_one
    let δ := ε / (A (n+2) + 1)
    have hδ : 0 < δ := div_pos hε hDen
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg s))).mpr
    intro x
    let G (u : ℝ) := iteratedDeriv n (f x) (t+u) - u • iteratedDeriv (n+1) (f x) t
    have hG (u : ℝ) :
        HasDerivAt G (iteratedDeriv (n+1) (f x) (t+u) - iteratedDeriv (n+1) (f x) t) u := by
      have hShift : HasDerivAt (fun r : ℝ => t+r) 1 u := (hasDerivAt_id' u).const_add t
      have hLinear := (hasDerivAt_id' u).smul_const (iteratedDeriv (n+1) (f x) t)
      simpa only [G, Function.comp_def, Pi.sub_def, one_smul] using ((hDeriv n x (t+u)).scomp u hShift).sub hLinear
    have hBoundG (u : ℝ) (hu : u ∈ Metric.ball (0 : ℝ) δ) :
        ‖iteratedDeriv (n+1) (f x) (t+u) - iteratedDeriv (n+1) (f x) t‖ ≤ ε := by
      have hu' : ‖u‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hu
      have hSmall := (lt_div_iff₀ hDen).mp hu'
      have hL := hLip n x t (t+u)
      rw [add_sub_cancel_left] at hL
      exact hL.trans (by linarith only [hSmall, norm_nonneg u])
    have hMean := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hG u).hasDerivWithinAt) hBoundG (Metric.mem_ball_self hδ) hs
    change ‖iteratedDeriv n (f x) (t+s) - iteratedDeriv n (f x) t -
      s • iteratedDeriv (n+1) (f x) t‖ ≤ ε * ‖s‖
    simpa only [G, add_zero, zero_smul, sub_zero, sub_right_comm] using hMean
  have hAll (m : ℕ) : ∀ n : ℕ, ContDiff ℝ m (D n) := by
    induction m with
    | zero =>
      intro n
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hStep n t).continuousAt)
    | succ m ih =>
      intro n
      change ContDiff ℝ ((m : ℕ∞ω) + 1) (D n)
      have hNext : deriv (D n) = D (n+1) := funext fun t => (hStep n t).deriv
      exact contDiff_succ_iff_deriv.mpr ⟨fun t => (hStep n t).differentiableAt, by simp,
        hNext.symm ▸ ih (n+1)⟩
  refine ⟨D 0, contDiff_infty.mpr (fun m => hAll m 0), fun t x => ?_⟩
  change iteratedDeriv 0 (f x) t = f x t
  rw [iteratedDeriv_zero]

end QG.Scalar.Fields
