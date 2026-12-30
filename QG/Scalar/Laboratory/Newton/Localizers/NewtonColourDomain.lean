import QG.Scalar.Integration.LocalTests.RegisteredColourInterval
import QG.Scalar.Scattering.Collision.Generators.LiftCoreOperator
import QG.Spectral.Core
import Mathlib.Analysis.SpecificLimits.Basic

/-! Closing the colour generator graph along finite-count approximants. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Scattering Recognition Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C : ℝ} {A : Set ℝ}

/-- Doubling the count and reducing the norm error by a factor of four
at each step gives a convergent sequence in the colour generator graph. -/
theorem newton_colour_domain (D : Interval c s visible first stage K near T C A)
    (hC : 0 ≤ C) {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (v : completedHilbert.E) (u : ℕ → completedHilbert.E)
    (hCore : ∀ k, u k ∈ collisionCore (base c))
    (hCount : ∀ k, finiteCount (base c) (2^k * n) (u k))
    (hError : ∀ k : ℕ, ‖v - u k‖ ≤ δ * (1/4 : ℝ)^k) :
    ∃ y, Graph D.generator.operator v y ∧
      ∀ z, Graph D.generator.operator (u 0) z → ‖y - z‖ ≤ 40 * C * ((n : ℝ) + 1) * δ := by
  choose w hw using fun k => D.step (2^k * n) (u k) (hCore k) (hCount k)
  have hGraph (k : ℕ) : Graph D.generator.operator (u k) (w k) := (hw k).1
  let M := 20 * C * ((n : ℝ) + 1) * δ
  have hStep (k : ℕ) : dist (w k) (w (k + 1)) ≤ M * (1/2 : ℝ)^k := by
    let N := 2^(k + 1) * n
    have hCurrent : finiteCount (base c) N (u k) :=
      finiteCount_mono
        (Nat.mul_le_mul_right n (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.le_succ k)))
        (hCount k)
    have hNext : finiteCount (base c) N (u (k + 1)) := hCount (k + 1)
    have hCountDiff : finiteCount (base c) N (u k - u (k + 1)) := by
      let P : Op completedHilbert := (base c).F.number.P (Iic (N : ℝ))
      change P (u k) = u k at hCurrent
      change P (u (k + 1)) = u (k + 1) at hNext
      change P (u k - u (k + 1)) = u k - u (k + 1)
      rw [map_sub, hCurrent, hNext]
    have hCoreDiff : u k - u (k + 1) ∈ collisionCore (base c) :=
      (collisionCoreSubmodule (base c)).sub_mem (hCore k) (hCore (k + 1))
    obtain ⟨a, ha, _, haNorm⟩ := D.step N _ hCoreDiff hCountDiff
    have hImage := graphUnique (graphSub (hGraph k) (hGraph (k + 1))) ha
    have hDiff : ‖u k - u (k + 1)‖ ≤ 2 * δ * (1/4 : ℝ)^k := by
      calc
        _ ≤ ‖u k - v‖ + ‖v - u (k + 1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ * (1/4 : ℝ)^k + δ * (1/4 : ℝ)^(k + 1) := by
          rw [norm_sub_rev (u k) v]
          exact add_le_add (hError k) (hError (k + 1))
        _ ≤ _ := by
          rw [pow_succ]
          nlinarith only [mul_nonneg hδ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) k)]
    have hPrice : (N : ℝ) + 1 ≤ 2 * (2 : ℝ)^k * ((n : ℝ) + 1) := by
      dsimp only [N]
      push_cast
      rw [pow_succ]
      have hPow : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith only [hPow]
    rw [dist_eq_norm, hImage]
    calc
      _ ≤ 5 * C * ((N : ℝ) + 1) * ‖u k - u (k + 1)‖ := haNorm
      _ ≤ 5 * C * (2 * (2 : ℝ)^k * ((n : ℝ) + 1)) * (2 * δ * (1/4 : ℝ)^k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPrice (by positivity)) hDiff
          (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (1/2 : ℝ)^k = (2 : ℝ)^k * (1/4 : ℝ)^k by rw [← mul_pow]; norm_num]
        dsimp only [M]
        ring
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) M (by norm_num) hStep)
  have hu : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hNull : Tendsto (fun k : ℕ => δ * (1/4 : ℝ)^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
          (by norm_num)).const_mul δ
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hNull
    rw [dist_eq_norm, norm_sub_rev]
    exact hError k
  refine ⟨y, graphLimit (D.generator.real id measurable_id).isClosed hu hy
    (Eventually.of_forall hGraph), ?_⟩
  intro z hz
  rw [graphUnique hz (hGraph 0)]
  calc
    ‖y - w 0‖ = dist (w 0) y := by rw [dist_comm, dist_eq_norm]
    _ ≤ M / (1 - 1/2) := dist_le_of_le_geometric_of_tendsto₀ (1/2) M (by norm_num) hStep hy
    _ = _ := by dsimp only [M]; ring

end QG.Scalar.Laboratory
