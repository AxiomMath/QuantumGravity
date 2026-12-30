import QG.Scalar.Scattering.Collision.Generators.CountAnalytic
import QG.Scalar.Scattering.RadialRegistration
import QG.Spectral.Core
import Mathlib.Analysis.SpecificLimits.Basic

/-! The local generator on vectors with dyadically decaying number tails. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- A linear finite-count graph bound and geometric count tails give domain
membership and control of the graph output relative to the finite-count input. -/
theorem newton_local_domain (c : Constants) (G : Spectrum completedHilbert)
    {C : ℝ} (hC : 0 ≤ C)
    (hStep : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ∃ y, Graph G.operator v y ∧ ‖y‖ ≤ C * ((n : ℝ) + 1) * ‖v‖)
    {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (v w : completedHilbert.E)
    (hn : finiteCount (base c) n w) (herr : ‖v - w‖ ≤ δ)
    (htail : let N : Spectrum completedHilbert := (base c).F.number
      ∀ k : ℕ, ‖v - N.P (Iic ((2^k * n : ℕ) : ℝ)) v‖ ≤ δ * (1/4 : ℝ)^k) :
    ∃ y, Graph G.operator v y ∧
      ∀ z, Graph G.operator w z → ‖y - z‖ ≤ 40 * C * ((n : ℝ) + 1) * δ := by
  let N : Spectrum completedHilbert := (base c).F.number
  let u : ℕ → completedHilbert.E
    | 0 => w
    | k + 1 => N.P (Iic ((2^(k+1) * n : ℕ) : ℝ)) v
  have hCount (k : ℕ) : finiteCount (base c) (2^k * n) (u k) := by
    cases k with
    | zero => simpa only [u, pow_zero, one_mul] using hn
    | succ k =>
      let B := Iic ((2^(k+1) * n : ℕ) : ℝ)
      change N.P B (N.P B v) = N.P B v
      have h := N.inter B B measurableSet_Iic measurableSet_Iic
      rw [inter_self] at h
      exact (DFunLike.congr_fun h v).symm
  have hError (k : ℕ) : ‖v - u k‖ ≤ δ * (1/4 : ℝ)^k := by
    cases k with
    | zero => simpa only [u, pow_zero, mul_one] using herr
    | succ k => exact htail (k + 1)
  choose a ha using fun k => hStep (2^k * n) (u k) (hCount k)
  have hGraph (k : ℕ) : Graph G.operator (u k) (a k) := (ha k).1
  let M := 4 * C * ((n : ℝ) + 1) * δ
  have hGeometric (k : ℕ) : dist (a k) (a (k + 1)) ≤ M * (1/2 : ℝ)^k := by
    let m := 2^(k+1) * n
    have hCurrent : finiteCount (base c) m (u k) := finiteCount_mono
      (Nat.mul_le_mul_right n (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.le_succ k)))
      (hCount k)
    have hNext : finiteCount (base c) m (u (k + 1)) := hCount (k + 1)
    have hCountDiff : finiteCount (base c) m (u k - u (k + 1)) := by
      let P := N.P (Iic (m : ℝ))
      change P (u k) = u k at hCurrent
      change P (u (k + 1)) = u (k + 1) at hNext
      change P (u k - u (k + 1)) = u k - u (k + 1)
      rw [map_sub, hCurrent, hNext]
    obtain ⟨b, hb, hbNorm⟩ := hStep m _ hCountDiff
    have hDiff : ‖u k - u (k + 1)‖ ≤ 2 * δ * (1/4 : ℝ)^k := calc
      _ ≤ ‖u k - v‖ + ‖v - u (k + 1)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ * (1/4 : ℝ)^k + δ * (1/4 : ℝ)^(k + 1) := by
        rw [norm_sub_rev (u k) v]
        exact add_le_add (hError k) (hError (k + 1))
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith only [mul_nonneg hδ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) k)]
    have hPrice : (m : ℝ) + 1 ≤ 2 * (2 : ℝ)^k * ((n : ℝ) + 1) := by
      dsimp only [m]
      push_cast
      rw [pow_succ]
      have hPow : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
      nlinarith only [hPow]
    rw [dist_eq_norm, graphUnique (graphSub (hGraph k) (hGraph (k + 1))) hb]
    calc
      _ ≤ C * ((m : ℝ) + 1) * ‖u k - u (k + 1)‖ := hbNorm
      _ ≤ C * (2 * (2 : ℝ)^k * ((n : ℝ) + 1)) * (2 * δ * (1/4 : ℝ)^k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPrice hC) hDiff (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show (1/2 : ℝ)^k = (2 : ℝ)^k * (1/4 : ℝ)^k by rw [← mul_pow]; norm_num]
        dsimp only [M]
        ring
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) M (by norm_num) hGeometric)
  have hu : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hNull : Tendsto (fun k : ℕ => δ * (1/4 : ℝ)^k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4)
          (by norm_num)).const_mul δ
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hNull
    rw [dist_eq_norm, norm_sub_rev]
    exact hError k
  refine ⟨y, graphLimit (G.real id measurable_id).isClosed hu hy
    (Eventually.of_forall hGraph), ?_⟩
  intro z hz
  have ha₀ : Graph G.operator w (a 0) := hGraph 0
  rw [graphUnique hz ha₀]
  calc
    ‖y - a 0‖ = dist (a 0) y := by rw [dist_comm, dist_eq_norm]
    _ ≤ M / (1 - 1/2) := dist_le_of_le_geometric_of_tendsto₀ (1/2) M (by norm_num) hGeometric hy
    _ = 8 * C * ((n : ℝ) + 1) * δ := by dsimp only [M]; ring
    _ ≤ _ := by
      gcongr
      norm_num

end QG.Scalar.Laboratory
