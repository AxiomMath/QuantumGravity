import QG.Scalar.Scattering.Transport.FieldVolterra
import QG.Scalar.Scattering.PairComparison.PairEvolution
import QG.Scalar.Scattering.UpperClock.Operators.UpperFiniteCountLimit
import QG.Boson.Vacuum

/-! Field-family continuity and action for strongly limiting finite-count groups. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel FiniteCount

open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private cutoff_group_dist from QG.Scalar.Scattering.UpperClock.Operators.UpperFiniteCountLimit
open private weight_tail_tendsto from QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup

variable {c : Constants} {x : Realized c}

private local instance : NormedAlgebra ℚ (Op x.H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

private theorem fieldCountCutoff_approx (A : Action x.H) (G : BoundedInteraction.Group x.H)
    (hG : ∀ s, G.U s = A.unitaryGroup s) (hcore : ∀ n, A.core n = occupationBelow x n)
    {u : ℝ → x.H.E} (hu : u ∈ fieldFamilies x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℝ, |r| ≤ A.radius → ∀ t : ℝ,
      ‖G.U r (u t) - A.evolve N r (u t)‖ ≤ ε := by
  obtain ⟨⟨n, hn⟩, _⟩ := fieldFamilies_wave hu
  obtain ⟨C, hC⟩ := fieldFamilies_bounded hu
  have hC₀ := (norm_nonneg (u 0)).trans (hC 0)
  have hvac : ‖x.F.o‖ = 1 := by
    have h := congrArg Complex.re (Boson.vacuum_unit x.F)
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
    nlinarith [norm_nonneg x.F.o]
  let z := (C : ℂ) • x.F.o
  have hz : ‖z‖ = C := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC₀, hvac, mul_one]
  have hmajor (t : ℝ) (j : ℕ) : Action.powerMajorant n (u t) j ≤
      Action.powerMajorant n z j := by
    unfold Action.powerMajorant
    rw [hz]
    gcongr
    exact hC t
  have hlim := (weight_tail_tendsto n z).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨n + k, fun r hr t => ?_⟩
  have hmem : u t ∈ A.core n := by
    rw [hcore]
    exact (mem_occupationBelow n (u t)).mpr ((finiteCount_iff n (u t)).mpr (fun m hm => hn m hm t))
  rw [hG r, ← dist_eq_norm, dist_comm]
  refine (cutoff_group_dist A hmem le_rfl hr).trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans hk.le)
  exact ((summable_nat_add_iff k).mpr (Action.powerMajorant_summable n (u t))).tsum_le_tsum
    (fun j => hmajor t (j + k)) ((summable_nat_add_iff k).mpr (Action.powerMajorant_summable n z))

private theorem fieldCountGroup_continuous (A : Action x.H) (G : BoundedInteraction.Group x.H)
    (hG : ∀ s, G.U s = A.unitaryGroup s) (hcore : ∀ n, A.core n = occupationBelow x n)
    (out : Bool) : FieldContinuous x out G := by
  intro u hu ε hε
  obtain ⟨C, hC⟩ := fieldFamilies_bounded hu
  obtain ⟨N, hN⟩ := fieldCountCutoff_approx A G hG hcore hu (ε / 2) (half_pos hε)
  have hcont : Continuous (A.evolve N) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hzero : A.evolve N 0 = 1 := by simp [Action.evolve]
  have hlim : Tendsto (A.evolve N) (𝓝 0) (𝓝 (1 : Op x.H)) :=
    hzero ▸ hcont.continuousAt.tendsto
  have hsmall := (tendsto_iff_dist_tendsto_zero.mp hlim).mul_const C
  rw [zero_mul] at hsmall
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhds_iff.mp (hsmall.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨min δ A.radius, lt_min hδ A.radius_pos, Eventually.of_forall fun t r hr => ?_⟩
  have hrδ : r ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hr.trans_le (min_le_left _ _)
  have hεr : dist (A.evolve N r) (1 : Op x.H) * C < ε / 2 := hδsmall hrδ
  rw [dist_eq_norm] at hεr
  calc
    ‖G.U r (u t) - u t‖ ≤ ‖G.U r (u t) - A.evolve N r (u t)‖ +
        ‖A.evolve N r (u t) - u t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := by
      apply add_le_add (hN r (hr.trans_le (min_le_right _ _)).le t)
      change ‖(A.evolve N r - 1) (u t)‖ ≤ _
      exact ((A.evolve N r - 1).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)).trans hεr.le)
    _ = ε := add_halves ε

/-- A finite-count group preserves the eventual field-family action of its
bounded compressions and is eventually continuous at zero on the finite families. -/
theorem fieldCountGroup (A : Action x.H) (G : BoundedInteraction.Group x.H)
    (hG : ∀ s, G.U s = A.unitaryGroup s) (hcore : ∀ n, A.core n = occupationBelow x n)
    (out : Bool)
    (hc : ∀ N, FieldAction out (fieldFamilies x) (fieldFamilies x) (A.compression N)) :
    FieldContinuous x out G ∧ ∀ s,
      FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U s)) := by
  refine ⟨fieldCountGroup_continuous A G hG hcore out, ?_⟩
  have hevolve (N : ℕ) (s : ℝ) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (A.evolve N s) := by
    unfold Action.evolve
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
    exact fieldFamilies_exp (((hc N).smul Complex.I).smul (s : ℂ))
  have hlocal (s : ℝ) (hs : |s| ≤ A.radius) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U s)) := by
    intro u hu
    apply fieldClose_approx
    intro ε hε
    obtain ⟨N, hN⟩ := fieldCountCutoff_approx A G hG hcore hu ε hε
    exact ⟨_, hevolve N s u hu, Eventually.of_forall (hN s hs)⟩
  intro s
  obtain ⟨m, hm⟩ := exists_nat_gt (|s| / A.radius + 1)
  have hm₀ : 0 < (m : ℝ) := (by positivity [A.radius_pos] : 0 < |s| / A.radius + 1).trans hm
  let r := s / (m : ℝ)
  have hr : |r| ≤ A.radius := by
    rw [show r = s / (m : ℝ) from rfl, abs_div, abs_of_pos hm₀, div_le_iff₀ hm₀]
    have h := (div_lt_iff₀ A.radius_pos).mp ((lt_add_one _).trans hm)
    linarith
  have hstep := hlocal r hr
  have hind (k : ℕ) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U ((k : ℝ) * r))) := by
    induction k with
    | zero =>
      have hzero : unitaryOp (G.U 0) = 1 := ContinuousLinearMap.ext G.zero
      simpa only [Nat.cast_zero, zero_mul, hzero] using FieldAction.one out (fieldFamilies x)
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * r)]
      have hcomp : unitaryOp (G.U (r + (k : ℝ) * r)) =
          (unitaryOp (G.U r)).comp (unitaryOp (G.U ((k : ℝ) * r))) :=
        ContinuousLinearMap.ext fun v => (G.add r ((k : ℝ) * r) v).symm
      rw [hcomp]
      exact hstep.comp ih
  have hs : (m : ℝ) * r = s := by
    dsimp [r]
    field_simp
  simpa only [hs] using hind m

end QG.Scalar.Scattering
