import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubePullback

/-! A finite dyadic list of cubes on the actual shell, with a unique owner
for almost every active momentum. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel

set_option maxHeartbeats 1000000

private theorem wickVertexDyadic_next (j : ℤ) : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

private theorem wickVertexHalfOpenRing_disjoint_of_le {s r : ℝ} (h : 2 * s ≤ r) :
    Disjoint (wickVertexHalfOpenRing s) (wickVertexHalfOpenRing r) := by
  refine Set.disjoint_left.mpr fun k hs hr => ?_
  obtain ⟨a, ha⟩ := hr.2
  obtain ⟨hl, hu⟩ := hs.1 a
  exact ha.elim (fun ha => by linarith) (fun ha => by linarith)

/-- Different dyadic rings have disjoint half-open representatives. -/
theorem wickVertexDyadicRing_disjoint {i j : ℤ} (h : i ≠ j) :
    Disjoint (wickVertexHalfOpenRing ((2 : ℝ) ^ i)) (wickVertexHalfOpenRing ((2 : ℝ) ^ j)) := by
  have hmono {i j : ℤ} (hij : i < j) :
      Disjoint (wickVertexHalfOpenRing ((2 : ℝ) ^ i)) (wickVertexHalfOpenRing ((2 : ℝ) ^ j)) := by
    apply wickVertexHalfOpenRing_disjoint_of_le
    rw [← wickVertexDyadic_next]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact (lt_or_gt_of_ne h).elim hmono fun hji => (hmono hji).symm

private theorem wickVertexDyadicRing_mem {k : Space3} {j : ℤ}
    (hl : (2 : ℝ) ^ j ≤ ‖k.ofLp‖) (hu : ‖k.ofLp‖ < (2 : ℝ) ^ (j + 1))
    (hne : ∀ a : Axis, k a ≠ -((2 : ℝ) ^ j)) :
    k ∈ wickVertexHalfOpenRing ((2 : ℝ) ^ j) := by
  have ht : 0 < (2 : ℝ) ^ j := by positivity
  refine ⟨?_, ?_⟩
  · intro a
    have h := (norm_le_pi_norm k.ofLp a).trans_lt hu
    rw [wickVertexDyadic_next, Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2⟩
  · by_contra! h
    apply (not_lt_of_ge hl)
    apply (pi_norm_lt_iff ht).2
    intro a
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨(h a).1.lt_of_ne (Ne.symm (hne a)), (h a).2⟩

private theorem wickVertex_maxNorm_compare (k : Space3) :
    ‖k.ofLp‖ ≤ ‖k‖ ∧ ‖k‖ ≤ 3 * ‖k.ofLp‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (fun a => PiLp.norm_apply_le k a), ?_⟩
  have hb (a : Axis) : (k a)^2 ≤ ‖k.ofLp‖^2 := by
    have h := norm_le_pi_norm k.ofLp a
    rw [Real.norm_eq_abs] at h
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [hb 0, hb 1, hb 2, sq_nonneg ‖k.ofLp‖]

/-- On a bounded Euclidean annulus bounded away from zero there is a finite
list of dyadic rings and hence a finite list of physical cubes. The
exceptional set consists of Cartesian ring faces. -/
theorem wickVertexCube_finiteShellList {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 0 < N) :
    ∃ J : Finset ℤ, ∀ᵐ k ∂(volume : Measure Space3), ‖k‖ ∈ Icc a b →
      ∃! u : ℤ × (Axis → ℤ), u.1 ∈ J ∧ u.2 ∈ wickVertexRingCubeKeys N ∧
        k ∈ wickVertexHalfOpenCube (((2 : ℝ) ^ u.1) / N) u.2 := by
  obtain ⟨L, hL⟩ := exists_mem_Ico_zpow (show 0 < a / 3 by positivity)
    (show 1 < (2 : ℝ) by norm_num)
  obtain ⟨U, hU⟩ := exists_mem_Ico_zpow hb (show 1 < (2 : ℝ) by norm_num)
  refine ⟨Finset.Icc L U, ?_⟩
  have hFaces := ae_all_iff.mpr fun j : ℤ => ae_all_iff.mpr fun v : Axis =>
    wickVertexCube_coordinate_ae_ne v (-((2 : ℝ) ^ j))
  filter_upwards [hFaces] with k hne hk
  have hnorm := wickVertex_maxNorm_compare k
  have hk₀ : 0 < ‖k.ofLp‖ := by linarith [hk.1, hnorm.2]
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow hk₀ (show 1 < (2 : ℝ) by norm_num)
  have hjL : L ≤ j := by
    by_contra! h
    have hz : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ L :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hh := (hj.2.trans_le hz).trans_le hL.1
    linarith [hk.1, hnorm.2]
  have hjU : j ≤ U := by
    by_contra! h
    have hz : (2 : ℝ) ^ (U + 1) ≤ (2 : ℝ) ^ j :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (hz.trans (hj.1.trans (hnorm.1.trans hk.2)))) hU.2
  have hr := wickVertexDyadicRing_mem hj.1 hj.2 (hne j)
  have hp (q : ℤ) := wickVertexHalfOpenRing_subdivision (s := (2 : ℝ) ^ q) (by positivity) hN
  rw [hp j] at hr
  obtain ⟨i, hi⟩ := mem_iUnion.mp hr
  obtain ⟨hik, hic⟩ := mem_iUnion.mp hi
  refine ⟨(j, i), ⟨Finset.mem_Icc.mpr ⟨hjL, hjU⟩, hik, hic⟩, ?_⟩
  rintro ⟨j', i'⟩ ⟨_, hi', hi'c⟩
  have hq {q : ℤ} {v : Axis → ℤ} (hv : v ∈ wickVertexRingCubeKeys N)
      (hvc : k ∈ wickVertexHalfOpenCube (((2 : ℝ) ^ q) / N) v) :
      k ∈ wickVertexHalfOpenRing ((2 : ℝ) ^ q) := by
    rw [hp q]
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hvc⟩⟩
  have hj' : j' = j := by
    by_contra hn
    exact Set.disjoint_left.mp (wickVertexDyadicRing_disjoint hn) (hq hi' hi'c) (hq hik hic)
  subst j'
  have hi' : i' = i := by
    by_contra hn
    exact Set.disjoint_left.mp (wickVertexHalfOpenCube_disjoint (by positivity) hn) hi'c hic
  subst i'
  rfl

end QG.Scalar.Fields
