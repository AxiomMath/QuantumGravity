import QG.Scalar.Scattering.Collision.Generators.FullCollisionData
import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
import QG.Scalar.Scattering.PairComparison.PairGraphSmall

/-! The small-energy graph bound for the installed full collision spectrum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private adjustedPairBlock_liftIntegrable originalMarkBlock_liftIntegrable
  from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem exists_adjustedPair_small_bound (p : Packets x) (A : CollisionData) :
    ∃ d > (0 : ℝ), ∃ J : ℝ, 0 ≤ J ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      CollisionLiftBoundAt p (pairOnlyBlock (pairKernel A c true)) D
        (J * (D^2 * (1 + |Real.log D|)^6)) := by
  obtain ⟨d, hd, K, hK, hSchur⟩ := exists_pair_energy_normalized_small_schur A c
  let H := pairSchurCartesianBound c 1
  have hH : 0 ≤ H := pairSchurCartesianBound_nonneg c zero_le_one
  let J : ℝ := (Fintype.card (Spins 2) : ℝ)^2 * H * K
  refine ⟨d, hd, J, by dsimp only [J]; positivity, ?_⟩
  intro D hD
  let U := (1 + |Real.log D|)^6
  let W := K * (D * U)
  have hW : 0 ≤ W := by dsimp only [W, U]; positivity [hD.1]
  let B := pairSchurCartesianBound c W
  have hB : 0 ≤ B := pairSchurCartesianBound_nonneg c hW
  let M := pairKernel A c true
  have hm := measurable_pairKernel A c true
  have hMarg (i j : Spins 2) :
      ShellWeightedMarginalAt p (pairEnergyNormalizedKernel M) D i j B B :=
    pairWeightedMarginalAt_of_fibreSchur p _ i j hW
      (measurable_pairEnergyNormalizedKernel hm i j)
      (fun P hP hPD a => hSchur D hD true i j P hP hPD a)
  have hfix := pair_energy_fixed_spectator_bound p M hm hD.1.le (fun _ _ => B) (fun _ _ => B) hMarg
  rw [pairEnergySchurConstant_uniform hB] at hfix
  let R : ℝ := (Fintype.card (Spins 2) : ℝ)^2 * B
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hfix' : ∀ (Q : BlockLaw), Q 2 2 = M →
      ∀ n (u v : x.H.E), boundedEnergy x (max D 0) u → boundedEnergy x (max D 0) v →
        ‖lifted p Q 2 2 n u v‖ ≤ R * max D 0 * ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+n : ℕ) : ℝ)} v‖ := by
    simpa only [max_eq_left hD.1.le] using hfix
  have hpair := pairOnlyBlock_count_bound_at p M D hR hfix'
  have he : R * max D 0 = J * (D^2 * U) := by
    rw [max_eq_left hD.1.le]
    dsimp only [R, B, J, H, W]
    rw [pairSchurCartesianBound_mul c (K * (D * U))]
    ring
  rwa [he] at hpair

private theorem ordinaryDegreeBudget_small {U : ℝ} (hU : U ∈ Icc (0 : ℝ) 1) (d : ℕ) :
    ordinaryDegreeBudget U 0 univ d ≤ U^2 * ordinaryDegreeBudget 1 0 univ d := by
  unfold ordinaryDegreeBudget
  by_cases hd : 5 ≤ d
  · have hcast : (5 : ℝ) ≤ d := by exact_mod_cast hd
    have he : (2 : ℝ) ≤ (d : ℝ) - 2 - 1/4 := by linarith
    have hp : U^((d : ℝ)-2-1/4) ≤ U^2 := by
      rw [← Real.rpow_natCast U 2]
      exact Real.rpow_le_rpow_of_exponent_ge' hU.1 hU.2 (by norm_num) he
    simp only [hd, mem_univ, and_self, ite_true, zero_mul, Real.exp_zero, mul_one, Real.one_rpow]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_comm _ _)
  · simp [hd]

private theorem ordinary_small_bound (hreserve : OrdinaryBandReserve p A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Icc (0 : ℝ) (1 / c.vertex),
      ∀ u v : collisionCoreSubmodule x, boundedEnergy x D u → boundedEnergy x D v →
        ‖collisionCoreElement p (higherOrdinaryBlock A c univ) u v‖ ≤ C * D^2 * ‖u‖ * ‖v‖ := by
  let F := ordinaryDegreeBudget 1 0 univ
  let M := ∑' d, F d
  have hM : 0 ≤ M := tsum_nonneg (ordinaryDegreeBudget_nonneg zero_le_one _ _)
  refine ⟨c.vertex^2 * M, by positivity, ?_⟩
  intro D hD u v hu hv
  have hU : c.vertex * D ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (vertex_pos c).le hD.1, by
      rw [mul_comm]
      exact (le_div_iff₀ (vertex_pos c)).mp hD.2⟩
  have hs : (∑' d, ordinaryDegreeBudget (c.vertex * D) 0 univ d) ≤ (c.vertex*D)^2 * M := by
    rw [← tsum_mul_left]
    exact (summable_ordinaryDegreeBudget hU.1 0 univ).tsum_le_tsum
      (ordinaryDegreeBudget_small hU) ((summable_ordinaryDegreeBudget zero_le_one 0 univ).mul_left _)
  calc
    _ ≤ (∑' d, ordinaryDegreeBudget (c.vertex*D) 0 univ d) * ‖u‖ * ‖v‖ :=
      higherOrdinaryBlock_collisionCoreElement_le p A (fun N w z => hreserve univ N D w z hD.1) u v hu hv
    _ ≤ (c.vertex*D)^2 * M * ‖u‖ * ‖v‖ := by gcongr
    _ = _ := by ring

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

/-- The adjusted pair, each mark and the summed ordinary reserve on the same
data satisfy the quadratic small-energy bound on the original collision graph. -/
theorem exists_small_graph_bound (hreserve : OrdinaryBandReserve p A) :
    ∃ d > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Ioc (0 : ℝ) d, ∀ N u v,
      boundedEnergy x D u → finiteCount x N u → Graph h.fullSignedRealization.K.operator u v →
        ‖v‖ ≤ C * ((N : ℝ) + 1) * (D^2 * (1 + |Real.log D|)^6) * ‖u‖ := by
  obtain ⟨d, hd, J, hJ, hp⟩ := exists_adjustedPair_small_bound p A
  obtain ⟨L, hL, ho⟩ := originalMarkBlock_count_bound_quadratic p A h.ratio_eq
  obtain ⟨M, hM, ha⟩ := addedMarkBlock_count_bound_quadratic p A h.mark_radius
  obtain ⟨R, hR, hr⟩ := ordinary_small_bound hreserve
  refine ⟨min d (1/c.vertex), lt_min hd (by positivity [vertex_pos c]), J+L+M+R, by positivity, ?_⟩
  intro D hD N u v huD huN hv
  let U := (1 + |Real.log D|)^6
  let w : collisionCoreSubmodule x := ⟨u, N, D, huD, huN⟩
  have hU : 1 ≤ U := by
    dsimp only [U]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one
      (le_add_of_nonneg_right (abs_nonneg (Real.log D))) 6
  have hbase := collisionLiftBoundAt_add (adjustedPairBlock_liftIntegrable p A)
    (originalMarkBlock_liftIntegrable p A h.ratio_eq)
    (hp D ⟨hD.1,hD.2.trans (min_le_left _ _)⟩) (ho D)
  have hjoined := collisionLiftBoundAt_add
    (collisionLiftIntegrable_add (adjustedPairBlock_liftIntegrable p A)
      (originalMarkBlock_liftIntegrable p A h.ratio_eq))
    (addedMarkBlock_lift_integrable p A h.mark_radius) hbase (ha D)
  have hlocal : CollisionLiftBoundAt p (prescribedBlock A c true) D
      (J * (D^2*U) + L * (max D 0)^2 + M * (max D 0)^2 + R * D^2) := by
    intro n u v hu hv hN
    rw [prescribedBlock_true_collisionCoreElement_add p A h.ratio_eq h.mark_radius h.integrable_ordinary]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (hjoined n u v hu hv hN)
      (hr D ⟨hD.1.le,hD.2.trans (min_le_right _ _)⟩ u v hu hv)).trans ?_
    have hN' : (1 : ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hR' : R*D^2 ≤ R*D^2*((n:ℝ)+1) := le_mul_of_one_le_right (by positivity) hN'
    calc
      _ ≤ (J * (D^2 * U) + L * (max D 0)^2 + M * (max D 0)^2) * ((n : ℝ)+1) * ‖u‖ * ‖v‖ +
          R*D^2*((n:ℝ)+1)*‖u‖*‖v‖ := by gcongr
      _ = _ := by ring
  have hbound : ‖h.fullCoreOperator w‖ ≤
      (J * (D^2*U) + L * (max D 0)^2 + M * (max D 0)^2 + R * D^2) *
        ((N : ℝ) + 1) * ‖w‖ := by
    unfold fullCoreOperator
    exact collisionLiftCoreOperator_norm_le_at _ _ _
      (by positivity [le_trans zero_le_one hU]) hlocal N w huD huN
  change Graph h.fullSignedSpectrum.operator u v at hv
  rw [h.fullSignedSpectrum_operator] at hv
  have hw : Graph h.fullCoreOperator.closure u (h.fullCoreOperator w) :=
    graphMem.mpr (LinearPMap.le_graph_of_le h.fullCoreOperator.le_closure (h.fullCoreOperator.mem_graph w))
  have he : v = h.fullCoreOperator w := (graphValue hv hw.choose).symm.trans (graphValue hw hw.choose)
  rw [he]
  change ‖h.fullCoreOperator w‖ ≤ _ * ‖u‖
  change ‖h.fullCoreOperator w‖ ≤ _ * ‖u‖ at hbound
  refine hbound.trans ?_
  have hcoef : J * (D^2*U) + L * (max D 0)^2 + M * (max D 0)^2 + R * D^2 ≤
      (J+L+M+R) * (D^2*U) := by
    rw [max_eq_left hD.1.le]
    have hDU : D^2 ≤ D^2 * U := le_mul_of_one_le_right (sq_nonneg _) hU
    rw [add_mul, add_mul, add_mul]
    gcongr
  calc
    _ ≤ (J+L+M+R) * (D^2*U) * ((N:ℝ)+1) * ‖u‖ := by gcongr
    _ = _ := by ring

end FullCollisionCoreBounds
end QG.Scalar.Scattering
