import QG.Approximation.Symbols.RayChange

/-! Two radial cutoffs, one for the Fourier profile and one for the mass on the conservation plane. Both have an exact central plateau. -/

noncomputable section
open Set NormedSpace Filter
open scoped Topology ContDiff
namespace QG.Approximation
open ScalarModel

def ComparableRadii (B : ℝ) (p k : Space3) :=
  ‖p‖ ≤ B * ‖k‖ ∧ ‖k‖ ≤ B * ‖p‖

variable {B C : ℝ} {p k y : Space3}

theorem ComparableRadii.trans (hk : ComparableRadii B p k) (hy : ComparableRadii C k y)
    (hb : 0 ≤ B) (hc : 0 ≤ C) : ComparableRadii (B*C) p y := by
  constructor
  · rw [mul_assoc]
    exact hk.1.trans (mul_le_mul_of_nonneg_left hy.1 hb)
  rw [mul_comm B,mul_assoc]
  exact hy.2.trans (mul_le_mul_of_nonneg_left hk.2 hc)

theorem ComparableRadii.ne (h : ComparableRadii B p k) (hp : p ≠ 0) : k ≠ 0 := by
  rintro rfl
  have := h.1
  rw [norm_zero,mul_zero] at this
  exact (norm_pos_iff.mpr hp).not_ge this

theorem ComparableRadii.self (p : Space3) (hB : 1 ≤ B) : ComparableRadii B p p :=
  ⟨le_mul_of_one_le_left (norm_nonneg _) hB,le_mul_of_one_le_left (norm_nonneg _) hB⟩

def spans (a b : ℕ) := max (stretch a) (stretch b)

theorem spans_ge (a b : ℕ) : 1 ≤ spans a b :=
  (Real.one_le_exp (x := a + a * Real.exp 1) (by positivity)).trans (le_max_left ..)

theorem ray_radius (D : Direction) {a b : ℕ} (j : SourceTensor) (θ : Box a b) (k : Space3) :
    ComparableRadii (spans a b) (rayChange D (fieldShape j θ) k) k := by
  have hb : stretch (fieldBox a b j) ≤ spans a b := by
    cases j <;> simp [spans,fieldBox]
  obtain ⟨h,h'⟩ := ray_bounds D (fieldShape j θ) k
  exact ⟨h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),
    h'.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

def shell (B : ℝ) (p k : Space3) :=
  taper (B*‖p‖)⁻¹ k * (1 - taper (‖p‖/(2*B))⁻¹ k)

theorem shell_one (hb : 0 < B) (hp : p ≠ 0) (h : ComparableRadii B p k) :
    shell B p k = 1 := by
  have ht : 2 * (‖p‖ / (2 * B)) ≤ ‖k‖ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [h.1]
  rw [shell,taper_inside (by positivity) h.2,taper_outside (by positivity) ht]
  norm_num

theorem shell_support (hb : 0 < B) (hp : p ≠ 0) (h : shell B p k ≠ 0) :
    ComparableRadii (2*B) p k := by
  constructor
  · by_contra! hl
    have ht : ‖k‖ ≤ ‖p‖/(2*B) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact h (by rw [shell,taper_inside (by positivity) ht,sub_self,mul_zero])
  by_contra! hl
  exact h (by rw [shell,taper_outside (by positivity) (by linarith),zero_mul])

theorem shell_nonneg (B : ℝ) (p k : Space3) : 0 ≤ shell B p k :=
  mul_nonneg window.nonneg (sub_nonneg.mpr window.le_one)

theorem shell_smooth (B : ℝ) (p : Space3) : ContDiff ℝ ∞ (shell B p) :=
  (taper_growth (B*‖p‖)⁻¹).1.mul
    (contDiff_const.sub (taper_growth (‖p‖/(2*B))⁻¹).1)

theorem shell_even (B : ℝ) (p k : Space3) : shell B p (-k) = shell B p k := by
  simp [shell,taper_even]

theorem shell_small (hb : 0 < B) (hp : p ≠ 0) {k : Space3} (hk : ‖k‖ ≤ ‖p‖/(2*B)) :
    shell B p k = 0 := by
  rw [shell,taper_inside (by positivity) hk,sub_self,mul_zero]

end QG.Approximation
