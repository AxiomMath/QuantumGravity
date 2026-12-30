import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexFrameCover

/-! Half-open cubical partitions of the maximum-norm rings. -/

noncomputable section

open Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option maxHeartbeats 1000000

/-- The outer half-open cube with the inner half-open cube removed. -/
def wickVertexHalfOpenRing (s : ℝ) : Set Space3 :=
  {k | (∀ a, k a ∈ Ico (-(2 * s)) (2 * s)) ∧ ∃ a, k a < -s ∨ s ≤ k a}

/-- The physical cube of side `t` with integer corner index `i`. -/
def wickVertexHalfOpenCube (t : ℝ) (i : Axis → ℤ) : Set Space3 :=
  {k | ∀ a, k a ∈ Ico (t * i a) (t * (i a + 1))}

/-- The closed cube used for the coefficient and chart estimates. -/
def wickVertexClosedCube (t : ℝ) (i : Axis → ℤ) : Set Space3 :=
  {k | ∀ a, k a ∈ Icc (t * i a) (t * (i a + 1))}

/-- Integer indices of the cubes between the aligned inner and outer faces. -/
def wickVertexRingCubeKeys (N : ℕ) : Finset (Axis → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Axis => Finset.Ico (-(2 * (N : ℤ))) (2 * N)).filter
    fun i => ∃ a, i a < -(N : ℤ) ∨ (N : ℤ) ≤ i a

theorem mem_wickVertexRingCubeKeys {N : ℕ} {i : Axis → ℤ} :
    i ∈ wickVertexRingCubeKeys N ↔
      (∀ a, -(2 * (N : ℤ)) ≤ i a ∧ i a < 2 * N) ∧
      ∃ a, i a < -(N : ℤ) ∨ (N : ℤ) ≤ i a := by
  classical
  simp only [wickVertexRingCubeKeys, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico]

/-- The floor index gives the unique owner of any physical point, including at
an internal cube face. -/
theorem mem_wickVertexHalfOpenCube_iff {t : ℝ} (ht : 0 < t) {i : Axis → ℤ} {k : Space3} :
    k ∈ wickVertexHalfOpenCube t i ↔ (fun a : Axis => ⌊k a / t⌋) = i := by
  unfold wickVertexHalfOpenCube
  rw [funext_iff]
  apply forall_congr'
  intro a
  rw [mem_Ico, Int.floor_eq_iff]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨(le_div_iff₀ ht).2 (by simpa only [mul_comm] using hl),
      (div_lt_iff₀ ht).2 (by simpa only [mul_comm] using hu)⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ ht).1 hl,
      by simpa only [mul_comm] using (div_lt_iff₀ ht).1 hu⟩

/-- An aligned positive subdivision gives an exact measurable partition of
the half-open ring. -/
theorem wickVertexHalfOpenRing_subdivision {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 0 < N) :
    wickVertexHalfOpenRing s = ⋃ i ∈ wickVertexRingCubeKeys N, wickVertexHalfOpenCube (s / N) i := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : 0 < s / (N : ℝ) := div_pos hs hN'
  have hbase : (N : ℝ) * (s / N) = s := by
    rw [mul_comm, div_mul_cancel₀ _ hN'.ne']
  have hkey (k : Space3) : (fun a : Axis => ⌊k a / (s / N)⌋) ∈ wickVertexRingCubeKeys N ↔
      k ∈ wickVertexHalfOpenRing s := by
    rw [mem_wickVertexRingCubeKeys]
    simp only [wickVertexHalfOpenRing, mem_ofPred_eq, Int.le_floor, Int.floor_lt, Int.cast_neg,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, le_div_iff₀ ht, div_lt_iff₀ ht]
    simp only [neg_mul, mul_assoc, hbase, mem_Ico]
  ext k
  simp only [mem_iUnion, mem_wickVertexHalfOpenCube_iff ht, exists_prop]
  constructor
  · intro hk
    exact ⟨_, (hkey k).2 hk, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (hkey k).1 hi

theorem wickVertexHalfOpenCube_disjoint {t : ℝ} (ht : 0 < t) {i j : Axis → ℤ} (hn : i ≠ j) :
    Disjoint (wickVertexHalfOpenCube t i) (wickVertexHalfOpenCube t j) := by
  refine Set.disjoint_left.mpr fun k hi hj => hn ?_
  exact ((mem_wickVertexHalfOpenCube_iff ht).1 hi).symm.trans
    ((mem_wickVertexHalfOpenCube_iff ht).1 hj)

theorem wickVertexHalfOpenCube_measurable (t : ℝ) (i : Axis → ℤ) :
    MeasurableSet (wickVertexHalfOpenCube t i) := by
  have hSet : wickVertexHalfOpenCube t i =
      ⋂ a : Axis, (fun k : Space3 => k a) ⁻¹' Ico (t * i a) (t * (i a + 1)) := by
    ext k
    simp only [wickVertexHalfOpenCube, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hSet]
  exact MeasurableSet.iInter fun a => measurableSet_Ico.preimage
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _ : Axis => ℝ))).measurable

theorem wickVertexClosedCube_compact (t : ℝ) (i : Axis → ℤ) :
    IsCompact (wickVertexClosedCube t i) := by
  let B : Set (Axis → ℝ) := univ.pi fun a => Icc (t * i a) (t * (i a + 1))
  have hb : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hc := hb.image (PiLp.continuous_toLp 2 (fun _ : Axis => ℝ))
  convert hc using 1
  ext k
  constructor
  · intro hk
    exact ⟨k.ofLp, fun a _ => hk a, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact fun a => hx a (mem_univ _)

end QG.Scalar.Fields
