import QG.Canonical.CellPatterns

/-! The clock row is continuous in the common pose and equals the
unit TT norm at the identity. This supplies a positive pose patch. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Canonical.CellPatterns

namespace ClockOverlap

def poseMatrix (p : Pose) : Mat3 :=
  turnZ (p 5) * turnY (p 4) * turnX (p 3)

def poseShift (p : Pose) : Space3 :=
  WithLp.toLp 2 ![p 0, p 1, p 2]

def movedPoint (p : Pose) (y : Space3) : Space3 :=
  WithLp.toLp 2 ((poseMatrix p).transpose.mulVec (y - poseShift p))

def movedTensor (g : Slice) (p : Pose) (y : Space3) : Mat3 :=
  poseMatrix p * Matrix.of (fun i j => g.1.val i j (movedPoint p y)) * (poseMatrix p).transpose

def overlapDensity (f g : Slice) (p : Pose) (y : Space3) : ℝ :=
  ∑ i, ∑ j, f.1.val i j y * movedTensor g p y i j

theorem turnX_zero : turnX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnX]

theorem turnY_zero : turnY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnY]

theorem turnZ_zero : turnZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnZ]

theorem poseMatrix_zero : poseMatrix 0 = 1 := by
  simp [poseMatrix, turnX_zero, turnY_zero, turnZ_zero]

theorem poseShift_zero : poseShift 0 = 0 := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [poseShift]

theorem movedPoint_zero (y : Space3) : movedPoint 0 y = y := by
  simp [movedPoint, poseMatrix_zero, poseShift_zero]

end ClockOverlap

open ClockOverlap

private theorem continuous_matrix_mul {X : Type} [TopologicalSpace X] {A B : X → Mat3}
    (hA : ∀ i j, Continuous (fun x => A x i j)) (hB : ∀ i j, Continuous (fun x => B x i j)) :
    ∀ i j, Continuous (fun x => (A x * B x) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun k _ => (hA i k).mul (hB k j)

private theorem continuous_poseMatrix (i j : Axis) : Continuous (fun p : Pose => poseMatrix p i j) := by
  apply continuous_matrix_mul (continuous_matrix_mul _ _) _
  all_goals
    intro i' j'
    fin_cases i' <;> fin_cases j' <;> simp [turnX, turnY, turnZ] <;> fun_prop

private theorem continuous_shift (i : Axis) : Continuous (fun p : Pose => poseShift p i) := by
  fin_cases i <;> simp [poseShift] <;> fun_prop

private theorem continuous_point_pose (y : Space3) : Continuous (fun p : Pose => movedPoint p y) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun j _ =>
    (continuous_poseMatrix j i).mul (continuous_const.sub (continuous_shift j))

private theorem continuous_point_space (p : Pose) : Continuous (movedPoint p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).sub continuous_const)

private theorem pose_density_continuous (f g : Slice) (y : Space3) :
    Continuous (fun p : Pose => overlapDensity f g p y) := by
  have hMid : ∀ i j, Continuous (fun p : Pose => Matrix.of (fun i j => g.1.val i j (movedPoint p y)) i j) :=
    fun i j => (g.1.val i j).continuous.comp (continuous_point_pose y)
  have hA := continuous_poseMatrix
  have hAt (i j : Axis) : Continuous (fun p : Pose => (poseMatrix p).transpose i j) := hA j i
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_matrix_mul (continuous_matrix_mul hA hMid) hAt i j)

private theorem space_density_continuous (f g : Slice) (p : Pose) :
    Continuous (overlapDensity f g p) := by
  have hMid : ∀ i j, Continuous (fun y : Space3 => Matrix.of (fun i j => g.1.val i j (movedPoint p y)) i j) :=
    fun i j => (g.1.val i j).continuous.comp (continuous_point_space p)
  have hA (i j : Axis) : Continuous (fun _ : Space3 => poseMatrix p i j) := continuous_const
  have hAt (i j : Axis) : Continuous (fun _ : Space3 => (poseMatrix p).transpose i j) := continuous_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (f.1.val i j).continuous.mul (continuous_matrix_mul (continuous_matrix_mul hA hMid) hAt i j)

private theorem matrix_mul_bound {A B : Mat3} {a b : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Axis) :
    ‖(A * B) i j‖ ≤ 3 * (a * b) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, a * b :=
      Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))
    _ = _ := by simp

private theorem poseMatrix_bound (p : Pose) (i j : Axis) : ‖poseMatrix p i j‖ ≤ 9 := by
  have hx (i j : Axis) : ‖turnX (p 3) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;>
      simp [turnX, Real.norm_eq_abs, Real.abs_cos_le_one, Real.abs_sin_le_one]
  have hy (i j : Axis) : ‖turnY (p 4) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;>
      simp [turnY, Real.norm_eq_abs, Real.abs_cos_le_one, Real.abs_sin_le_one]
  have hz (i j : Axis) : ‖turnZ (p 5) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;>
      simp [turnZ, Real.norm_eq_abs, Real.abs_cos_le_one, Real.abs_sin_le_one]
  have h := matrix_mul_bound (matrix_mul_bound hz hy) hx i j
  norm_num [poseMatrix] at h ⊢
  exact h

private def componentBound (g : Slice) : ℝ :=
  ∑ i, ∑ j, SchwartzMap.seminorm ℝ 0 0 (g.1.val i j)

private theorem componentBound_spec (g : Slice) (y : Space3) (i j : Axis) :
    ‖g.1.val i j y‖ ≤ componentBound g := by
  apply (SchwartzMap.norm_le_seminorm ℝ (g.1.val i j) y).trans
  apply (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 0 (g.1.val i j))
    (fun k _ => apply_nonneg _ _) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j' _ => apply_nonneg _ _)
    (Finset.mem_univ i)

private theorem moved_bound (g : Slice) (p : Pose) (y : Space3) (i j : Axis) :
    ‖movedTensor g p y i j‖ ≤ 729 * componentBound g := by
  have hb := matrix_mul_bound
    (matrix_mul_bound (poseMatrix_bound p) (componentBound_spec g (movedPoint p y)))
    (fun i j => poseMatrix_bound p j i) i j
  change ‖movedTensor g p y i j‖ ≤ _ at hb
  exact hb.trans_eq (by ring)

theorem poseOverlap_continuous (f g : Slice) : Continuous (poseOverlap f g) := by
  let B : Space3 → ℝ := fun y => ∑ i, ∑ j, ‖f.1.val i j y‖ * (729 * componentBound g)
  change Continuous (fun p => ∫ y, overlapDensity f g p y)
  apply continuous_of_dominated (bound := B)
  · exact fun p => (space_density_continuous f g p).aestronglyMeasurable
  · intro p
    filter_upwards [] with y
    calc
      ‖overlapDensity f g p y‖ ≤ ∑ i, ‖∑ j, f.1.val i j y * movedTensor g p y i j‖ :=
        norm_sum_le _ _
      _ ≤ B y := by
        apply Finset.sum_le_sum
        intro i hi
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (moved_bound g p y i j) (norm_nonneg _)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (SchwartzMap.integrable (f.1.val i j)).norm.mul_const _
  · exact Filter.Eventually.of_forall (pose_density_continuous f g)

theorem poseOverlap_identity (f g : Slice) (hf : f.2 = 0) : poseOverlap f g 0 = flat f g := by
  change (∫ y, overlapDensity f g 0 y) = _
  simp [overlapDensity, flat, hf, movedTensor, poseMatrix_zero, movedPoint_zero]

/-- Any finite collection of normalized tensor clocks has a common
nonempty open patch of visibility. -/
theorem clockOverlap_patch {ι : Type} [Fintype ι] (f : ι → Slice)
    (ht : ∀ i, (f i).2 = 0) (hn : ∀ i, flat (f i) (f i) = 1) :
    ∃ r > (0 : ℝ), ∀ i p, ‖p‖ < r → (1 / 2 : ℝ) ≤ poseOverlap (f i) (f i) p := by
  have hZero (i : ι) : poseOverlap (f i) (f i) (0 : Pose) = 1 :=
    (poseOverlap_identity _ _ (ht i)).trans (hn i)
  have hOne (i : ι) : ∀ᶠ p in 𝓝 (0 : Pose), (1 / 2 : ℝ) ≤ poseOverlap (f i) (f i) p :=
    ((continuousAt_const.eventually_lt (poseOverlap_continuous _ _).continuousAt
      (show (1 / 2 : ℝ) < poseOverlap (f i) (f i) (0 : Pose) by rw [hZero]; norm_num))).mono
        fun _ h => h.le
  have hAll : ∀ᶠ p in 𝓝 (0 : Pose), ∀ i, (1 / 2 : ℝ) ≤ poseOverlap (f i) (f i) p :=
    Filter.eventually_all.mpr hOne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hAll
  exact ⟨r, hr, fun i p hp => hball (by simpa [Metric.mem_ball, dist_zero_right] using hp) i⟩

end QG.Scalar.Laboratory
