import QG.Approximation.Symbols.FieldTest
import QG.Approximation.Symbols.TagSum

/-! Annular support and the effect of the two shape parameters on a tag. Only a bounded factor separates the physical scaled radius from the center of a contributing tag. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {a b g s : ℕ}

def outerSpan (a b : ℕ) := 2 * spans a b * spans a b

theorem spans_pos (a b : ℕ) : 0 < spans a b :=
  zero_lt_one.trans_le (spans_ge a b)

theorem outerSpan_ge (a b : ℕ) : 1 ≤ outerSpan a b := by
  have h := spans_ge a b
  exact one_le_mul_of_one_le_of_one_le (by linarith) h

namespace Profile
variable (f : Profile) {p : Space3} {B : ℝ} (hb : 0 < B) (hp : p ≠ 0) (w : Space3)

theorem stop (z i : Slot g s) (j : SourceTensor) (k : Space3) (h : shell B p k = 0) :
    unshaped (f.column hb hp w z.column) j i k = 0 := by
  rw [transmitted]
  simp [valueAt,h]

theorem annular (z : Slot g s) :
    Annular (f.column hb hp w z.column) := by
  refine ⟨⟨‖p‖/(2*B),by positivity,fun j i k hk => f.stop hb hp w z i j k (shell_small hb hp hk)⟩,
    ⟨2*B*‖p‖,by positivity,fun j i k hk => f.stop hb hp w z i j k ?_⟩⟩
  exact by_contra fun h => hk.not_ge (shell_support hb hp h).2

theorem narrowed (δ : ℝ) (z i : Slot g s) (j : SourceTensor) (k : Space3) :
    unshaped ((f.narrow δ p).column hb hp w z.column) j i k =
      aperture δ p k • unshaped (f.column hb hp w z.column) j i k := by
  rw [transmitted,transmitted]
  split
  · simp only [narrow,valueAt,smul_smul,mul_left_comm (aperture _ _ _)]
  rw [smul_zero]

variable (D : Direction) (A : ℕ)

theorem near (z i : Slot g s) (j : SourceTensor) (θ : Box a b) (k : Space3)
    (h : ideal D A (f.column (spans_pos a b) hp w z.column) j i (θ,k) ≠ 0) :
    ComparableRadii (outerSpan a b) p k := by
  have hn : shell (spans a b) p (rayChange D (fieldShape j θ) k) ≠ 0 := by
    intro he
    exact h (by simp only [ideal,f.stop _ hp w z i j _ he,smul_zero])
  exact (shell_support (spans_pos a b) hp hn).trans (ray_radius D j θ k)
    (by have := spans_pos a b; positivity) (spans_pos a b).le

def weight (a b : ℕ) (δ : ℝ) (p k : Space3) :=
  shell (outerSpan a b) p k * aperture δ p k

theorem ideal_weight (δ : ℝ) (z i : Slot g s) (j : SourceTensor) (θ : Box a b) (k : Space3) :
    ideal D A ((f.narrow δ p).column (spans_pos a b) hp w z.column) j i (θ,k) =
      weight a b δ p k • ideal D A (f.column (spans_pos a b) hp w z.column) j i (θ,k) := by
  have he : ideal D A ((f.narrow δ p).column (spans_pos a b) hp w z.column) j i (θ,k) =
      aperture δ p k • ideal D A (f.column (spans_pos a b) hp w z.column) j i (θ,k) := by
    simp only [ideal,narrowed,rayChange,aperture_ray _ _ _ (show 0 < rayScale D _ _ from Real.exp_pos _)]
    rw [smul_comm (aperture δ p k),smul_comm (aperture δ p k)]
  rw [he,weight]
  by_cases h : ideal D A (f.column (spans_pos a b) hp w z.column) j i (θ,k) = 0
  · rw [h,smul_zero,smul_zero]
  rw [shell_one (zero_lt_one.trans_le (outerSpan_ge _ _)) hp (f.near hp w D A z i j θ k h),one_mul]

theorem weight_regular (a b : ℕ) (δ : ℝ) (hp : p ≠ 0) : Continuous (weight a b δ p) := by
  let q := Profile.mk (aperture δ p) (fun _ h => aperture_smooth δ p h) (aperture_even _ _)
  exact (q.regular (zero_lt_one.trans_le (outerSpan_ge a b)) hp).continuous

theorem weight_pos (a b : ℕ) (δ : ℝ) (p k : Space3) : 0 ≤ weight a b δ p k :=
  mul_nonneg (shell_nonneg ..) window.nonneg

theorem weight_center (a b : ℕ) (δ : ℝ) (hp : p ≠ 0) : weight a b δ p p = 1 := by
  rw [weight,shell_one (zero_lt_one.trans_le (outerSpan_ge _ _)) hp
    (ComparableRadii.self _ (outerSpan_ge _ _)),aperture_one δ hp,mul_one]

end Profile
end QG.Approximation
