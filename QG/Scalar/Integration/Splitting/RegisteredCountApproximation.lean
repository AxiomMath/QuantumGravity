import QG.ScalarModel.CollisionLaw
import QG.Boson.Vacuum
import QG.Scalar.Scattering.UpperClock.Operators.UpperFiniteCountLimit

/-! Uniform approximation by the finite-count groups on bounded families. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering
open Scattering.FiniteCount (Action)
open private cutoff_group_dist from QG.Scalar.Scattering.UpperClock.Operators.UpperFiniteCountLimit
open private weight_tail_tendsto from QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup

set_option autoImplicit false

/-- All sufficiently large cutoffs approximate the count group uniformly
over a family bounded in count and norm, throughout the action radius. -/
theorem count_approximation {c : Constants} {x : Realized c} (A : FiniteCount.Action x.H)
    (hCore : ∀ n v, v ∈ A.core n ↔ finiteCount x n v) (u : ℝ → x.H.E)
    {n : ℕ} (hn : ∀ t, finiteCount x n (u t)) {C : ℝ} (hC : ∀ t, ‖u t‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, |s| ≤ A.radius → ∀ t,
      ‖A.unitaryGroup s (u t) - A.evolve N s (u t)‖ ≤ ε := by
  have hC₀ := (norm_nonneg (u 0)).trans (hC 0)
  have hvac : ‖x.F.o‖ = 1 := by
    have h := congrArg Complex.re (Boson.vacuum_unit x.F)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
    nlinarith [norm_nonneg x.F.o]
  let z := (C : ℂ) • x.F.o
  have hz : ‖z‖ = C := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC₀, hvac, mul_one]
  have hmajor (t : ℝ) (j : ℕ) :
      Action.powerMajorant n (u t) j ≤ Action.powerMajorant n z j := by
    unfold Action.powerMajorant
    rw [hz]
    gcongr
    exact hC t
  have hlim := (weight_tail_tendsto n z).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop (n + k)] with N hN
  intro s hs t
  rw [← dist_eq_norm, dist_comm]
  have hsum :=
    ((summable_nat_add_iff k).mpr (Action.powerMajorant_summable n (u t))).tsum_le_tsum
      (fun j => hmajor t (j + k)) ((summable_nat_add_iff k).mpr (Action.powerMajorant_summable n z))
  exact (cutoff_group_dist A ((hCore n (u t)).mpr (hn t)) hN hs).trans
    ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hk.le)


end QG.Scalar.Integration.RegisteredSplitting
