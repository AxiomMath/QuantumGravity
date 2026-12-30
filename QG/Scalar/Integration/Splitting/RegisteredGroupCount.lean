import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Integration.Splitting.RegisteredColourClosure
import QG.Scalar.Scattering.Gram

/-! Actual count compressions act on the group families, including free orbits. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Scattering FiniteCount
open private occupationBelow mem_occupationBelow from QG.Scalar.Scattering.PairComparison.PairEvolution
open private fieldCountCutoff_approx from QG.Scalar.Scattering.Transport.FieldCountGroup
open private cutoff_group_dist from QG.Scalar.Scattering.UpperClock.Operators.UpperFiniteCountLimit
open private weight_tail_tendsto from QG.Scalar.Scattering.UpperClock.Operators.FiniteCountGroup
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {out : Bool}

private local instance : NormedAlgebra ℚ (Op x.H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Op x.H)

theorem groupFamilies_number (x : Realized c) (n : ℕ) (out : Bool) :
    FieldAction out (groupFamilies x) (groupFamilies x) (x.F.number.P (Iic (n : ℝ))) := by
  apply groupFamilies_action
  · intro u hu ε hε
    obtain ⟨v, hv, hNear⟩ := fieldFamilies_number x n out u hu ε hε
    exact ⟨v, groupFamilies_field x hv, hNear⟩
  · intro v
    simp_rw [delay_number_free_commute _ measurableSet_Iic]
    exact fieldClose_base out (groupFamilies_free x _)

private theorem groupFamilies_bounded (u : ℝ → x.H.E) (hu : u ∈ groupFamilies x) :
    ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C := by
  obtain ⟨f, hf, v, rfl⟩ := groupFamilies_mem.mp hu
  obtain ⟨C, hC⟩ := fieldFamilies_bounded hf
  refine ⟨C + ‖v‖, fun t => (norm_add_le _ _).trans ?_⟩
  rw [free_norm]
  exact add_le_add (hC t) le_rfl

private theorem groupFamilies_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → Op x.H} {R : Op x.H} (h : Tendsto T l (𝓝 R))
    (hT : ∀ i, FieldAction out (groupFamilies x) (groupFamilies x) (T i)) :
    FieldAction out (groupFamilies x) (groupFamilies x) R := by
  intro u hu
  obtain ⟨C, hC⟩ := groupFamilies_bounded u hu
  apply fieldClose_approx
  intro ε hε
  have hDist := (tendsto_iff_dist_tendsto_zero.mp h).mul_const C
  rw [zero_mul] at hDist
  obtain ⟨i, hi⟩ := (hDist.eventually (gt_mem_nhds hε)).exists
  refine ⟨_, hT i u hu, Eventually.of_forall fun t => ?_⟩
  rw [dist_comm, dist_eq_norm] at hi
  rw [← sub_apply]
  exact ((R-T i).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)).trans hi.le)

theorem groupFamilies_exp {T : Op x.H} (hT : FieldAction out (groupFamilies x) (groupFamilies x) T) :
    FieldAction out (groupFamilies x) (groupFamilies x) (exp T) :=
  groupFamilies_limit (exp_series_hasSum_exp' (𝕂 := ℂ) T)
    (fun s => FieldAction.sum s _ (fun j _ => (hT.pow j).smul _))

private theorem groupCount_free_approx (A : Action x.H)
    (hcore : ∀ n, A.core n = occupationBelow x n) {n : ℕ} {v : x.H.E} (hv : v ∈ A.core n)
    {s : ℝ} (hs : |s| ≤ A.radius) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ t : ℝ,
      ‖A.unitaryGroup s (x.F.free t v) - A.evolve N s (x.F.free t v)‖ ≤ ε := by
  have hvN := (mem_occupationBelow n v).mp (hcore n ▸ hv)
  have hlim := (weight_tail_tendsto n v).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨n+k, fun t => ?_⟩
  have ht : finiteCount x n (x.F.free t v) := by
    change x.F.number.P (Iic (n : ℝ)) (x.F.free t v) = _
    rw [delay_number_free_commute _ measurableSet_Iic, show x.F.number.P (Iic (n : ℝ)) v = v from hvN]
  have hmem : x.F.free t v ∈ A.core n := by
    rw [hcore]
    exact (mem_occupationBelow n _).mpr ht
  have hMajor (j : ℕ) : Action.powerMajorant n (x.F.free t v) (j+k) =
      Action.powerMajorant n v (j+k) := by
    simp only [Action.powerMajorant, free_norm]
  have hCut := cutoff_group_dist A hmem (N := n+k) (k := k) le_rfl hs
  rw [← dist_eq_norm, dist_comm]
  simp only [hMajor] at hCut
  exact hCut.trans hk.le

/-- The compressions of the actual count evolution preserve the group family
space at the chosen end, with the all-singletons input included. -/
theorem CountEvolution.group_action {F : ℕ → Op x.H}
    {U : ℝ → Unitary x.H x.H} (h : CountEvolution x F U)
    (hF : ∀ n, FieldAction out (groupFamilies x) (groupFamilies x) (F n)) (t : ℝ) :
    FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp (U t)) := by
  obtain ⟨A, hCore, hComp, hU⟩ := h
  let G : BoundedInteraction.Group x.H :=
    ⟨A.unitaryGroup, A.unitaryGroup_add, A.unitaryGroup_continuous⟩
  have hEq (n : ℕ) : A.core n = occupationBelow x n :=
    Submodule.ext fun v => (hCore n v).trans (mem_occupationBelow n v).symm
  have hCompression (n : ℕ) : FieldAction out (groupFamilies x) (groupFamilies x) (A.compression n) := by
    rw [hComp]
    have hN := groupFamilies_number x n out
    exact (hN.mul (hF n)).mul hN
  have hEvolve (N : ℕ) (s : ℝ) :
      FieldAction out (groupFamilies x) (groupFamilies x) (A.evolve N s) := by
    unfold Action.evolve
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
    exact groupFamilies_exp (((hCompression N).smul Complex.I).smul (s : ℂ))
  have hLocal (s : ℝ) (hs : |s| ≤ A.radius) :
      FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp (G.U s)) := by
    apply groupFamilies_action
    · intro u hu
      apply fieldClose_approx
      intro ε hε
      obtain ⟨N, hN⟩ := fieldCountCutoff_approx A G (fun _ => rfl) hEq hu ε hε
      exact ⟨_, hEvolve N s u (groupFamilies_field x hu), Eventually.of_forall (hN s hs)⟩
    · have hFinite {n : ℕ} {v : x.H.E} (hv : v ∈ A.core n) :
          (fun t => G.U s (x.F.free t v)) ∈ fieldClose out (groupFamilies x) := by
        apply fieldClose_approx
        intro ε hε
        obtain ⟨N, hN⟩ := groupCount_free_approx A hEq hv hs hε
        exact ⟨_, hEvolve N s _ (groupFamilies_free x v), Eventually.of_forall hN⟩
      intro v
      apply fieldClose_approx
      intro ε hε
      obtain ⟨w, hw, hNear⟩ := A.dense.exists_dist_lt v hε
      obtain ⟨n, hn⟩ := mem_iUnion.mp hw
      refine ⟨_, hFinite hn, Eventually.of_forall fun t => ?_⟩
      change ‖G.U s (x.F.free t v) - G.U s (x.F.free t w)‖ ≤ ε
      rw [← map_sub (G.U s), (G.U s).norm_map, ← map_sub (x.F.free t), free_norm, ← dist_eq_norm]
      exact hNear.le
  obtain ⟨m, hm⟩ := exists_nat_gt (|t| / A.radius + 1)
  have hm₀ : 0 < (m : ℝ) := (by positivity [A.radius_pos] : 0 < |t| / A.radius + 1).trans hm
  let r := t / (m : ℝ)
  have hr : |r| ≤ A.radius := by
    rw [show r = t / (m : ℝ) from rfl, abs_div, abs_of_pos hm₀, div_le_iff₀ hm₀]
    have hBound := (div_lt_iff₀ A.radius_pos).mp ((lt_add_one _).trans hm)
    linarith
  have hIter (k : ℕ) :
      FieldAction out (groupFamilies x) (groupFamilies x) (unitaryOp (G.U ((k : ℝ) * r))) := by
    induction k with
    | zero =>
      have hZero : unitaryOp (G.U 0) = 1 := ContinuousLinearMap.ext G.zero
      simpa only [Nat.cast_zero, zero_mul, hZero] using FieldAction.one out (groupFamilies x)
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * r)]
      have hCompose : unitaryOp (G.U (r + (k : ℝ) * r)) =
          (unitaryOp (G.U r)).comp (unitaryOp (G.U ((k : ℝ) * r))) :=
        ContinuousLinearMap.ext fun v => (G.add r ((k : ℝ) * r) v).symm
      rw [hCompose]
      exact (hLocal r hr).comp ih
  have hTime : (m : ℝ) * r = t := by
    dsimp [r]
    field_simp
  rw [hU]
  simpa only [hTime] using hIter m


end QG.Scalar.Integration.RegisteredSplitting
