import QG.Scalar.Fields.SplitStress.LabSplitBumps
import Mathlib.Analysis.Calculus.MeanValue

/-! Continuity of the spatial probes in the Schwartz topology. -/

noncomputable section

open Filter Metric Set SchwartzMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Canonical.AppliedStress (centerBump)

set_option autoImplicit false

private theorem labSplit_translate_continuous (f : Test) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : tsupport (f : Space3 → ℝ) ⊆ ball 0 ρ) :
    Continuous (fun a : Space3 => compSubConstCLM ℝ a f) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  apply ((schwartz_withSeminorms ℝ Space3 ℝ).tendsto_nhds _ _).2
  rintro ⟨k, n⟩ ε hε
  let C := SchwartzMap.seminorm ℝ 0 (n + 1) f
  let L := ρ + ‖a‖ + 1
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hC : 0 ≤ C := apply_nonneg _ _
  have hlim : Tendsto (fun b : Space3 => L ^ k * C * ‖b - a‖) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun b : Space3 => L ^ k * C * ‖b - a‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto a
  filter_upwards [ball_mem_nhds a zero_lt_one, hlim.eventually (Iio_mem_nhds hε)]
    with b hb hsmall
  have hab : ‖b - a‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hb
  apply lt_of_le_of_lt _ hsmall
  change SchwartzMap.seminorm ℝ k n (compSubConstCLM ℝ b f - compSubConstCLM ℝ a f) ≤ _
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity)
  intro z
  have hDiff (c : Space3) : ContDiff ℝ n (fun y : Space3 => f (y - c)) :=
    (f.smooth n).comp (contDiff_id.sub contDiff_const)
  change ‖z‖ ^ k * ‖iteratedFDeriv ℝ n
    ((fun y : Space3 => f (y - b)) - (fun y => f (y - a))) z‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hDiff b).contDiffAt (hDiff a).contDiffAt,
    iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  by_cases hz : ‖z‖ ≤ L
  · have hd := (f.smooth ⊤).differentiable_iteratedFDeriv (m := n)
      (by exact_mod_cast ENat.natCast_lt_top n)
    have hgrad (w : Space3) : ‖fderiv ℝ (iteratedFDeriv ℝ n (f : Space3 → ℝ)) w‖ ≤ C := by
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [pow_zero, one_mul] using f.le_seminorm ℝ 0 (n + 1) w
    have hmean := (convex_univ : Convex ℝ (univ : Set Space3)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w _ => hgrad w) (mem_univ (z - a)) (mem_univ (z - b))
    have hdiff : (z - b) - (z - a) = -(b - a) := by abel
    rw [hdiff, norm_neg] at hmean
    calc
      _ ≤ L ^ k * (C * ‖b - a‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hmean (norm_nonneg _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  · have hzero (c : Space3) (hc : ‖c‖ ≤ ‖a‖ + 1) :
        iteratedFDeriv ℝ n (f : Space3 → ℝ) (z - c) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      have hw := hf (tsupport_iteratedFDeriv_subset n ht)
      simp only [mem_ball, dist_zero_right] at hw
      have htri := norm_add_le (z - c) c
      rw [sub_add_cancel] at htri
      apply hz
      dsimp only [L]
      linarith
    have hb_bound : ‖b‖ ≤ ‖a‖ + 1 := by
      have htri := norm_add_le (b - a) a
      rw [sub_add_cancel] at htri
      linarith
    rw [hzero b hb_bound, hzero a (by linarith), sub_self, norm_zero, mul_zero]
    positivity

/-- The normalized spatial probe varies continuously in its centre as a Schwartz test. -/
theorem labSplitSpace_continuous (R : Smoothing) (ρ : ℝ) (hρ : 0 < ρ) :
    Continuous (labSplitSpace R ρ hρ) := by
  let f := labSplitSpace R ρ hρ 0
  have hc := labSplit_translate_continuous f hρ.le (labSplit_centerShape R hρ 0).2.2.1
  have hEq : (fun a : Space3 => compSubConstCLM ℝ a f) = labSplitSpace R ρ hρ := by
    funext a
    ext y
    simp only [f, compSubConstCLM_apply, labSplit_centerFormula, centerBump, sub_zero]
  rwa [hEq] at hc

/-- The reciprocal-width stage probes are continuous in their centre. -/
theorem labSplitBump_continuous (R : Smoothing) (n : ℕ) : Continuous (labSplitBump R n) :=
  labSplitSpace_continuous R _ (by positivity)

end QG.Scalar.Fields
