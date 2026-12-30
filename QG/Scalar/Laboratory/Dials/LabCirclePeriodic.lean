import QG.Scalar.Measurements.Survey.Apparatus.SlotProfile
import QG.Canonical.Controller

/-! Smooth compact controls extended through the circle seam. -/

noncomputable section
open Filter Set
open scoped Classical Topology
namespace QG.Scalar.Laboratory

private def circleCutoff (u : ℝ) := Real.smoothTransition ((36 - u^2) / 20)

private theorem circleCutoff_eq_one {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 4) :
    circleCutoff u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : u ^ 2 ≤ 16 := by
    have h : |u| ≤ 4 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  linarith

private theorem circleCutoff_zero {u : ℝ} (hu : u ∉ Icc (-6 : ℝ) 6) :
    circleCutoff u = 0 := by
  have h : 6 < |u| := lt_of_not_ge fun h => hu (abs_le.mp h)
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 36 ≤ u^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  linarith

private theorem circleCutoff_smooth (k : ℕ∞) : ContDiff ℝ k circleCutoff := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Extend a smooth function from the active interval to the period-16 circle. -/
def circleControl (F : ℝ → V) (u : ℝ) :=
  ∑' n : ℤ, circleCutoff (u + (n : ℝ)*16) • F (u + (n : ℝ)*16)

theorem circleControl_periodic (F : ℝ → V) : Function.Periodic (circleControl F) 16 := by
  intro u
  unfold circleControl
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ =>
    circleCutoff (u + (n : ℝ)*16) • F (u + (n : ℝ)*16))]
  apply tsum_congr
  intro n
  have h : u + 16 + (n : ℝ)*16 = u + ((Equiv.addRight (1 : ℤ) n : ℤ) : ℝ)*16 := by
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    ring
  rw [h]

private theorem circleControl_finite (F : ℝ → V) {u v : ℝ} (hv : v ∈ Ioo (u-1) (u+1)) :
    let s := Finset.Icc ⌊-(|u| + 7)⌋ ⌈|u| + 7⌉
    circleControl F v = ∑ n ∈ s, circleCutoff (v + (n : ℝ)*16) • F (v + (n : ℝ)*16) := by
  dsimp
  apply tsum_eq_sum
  intro n hn
  have hout : v + (n : ℝ)*16 ∉ Icc (-6 : ℝ) 6 := by
    intro h
    have hv₁ : -(|u| + 1) < v := by linarith [hv.1, neg_abs_le u]
    have hv₂ : v < |u| + 1 := by linarith [hv.2, le_abs_self u]
    have hlo : -(|u| + 7) ≤ (n : ℝ) := by nlinarith [h.1, abs_nonneg u]
    have hhi : (n : ℝ) ≤ |u| + 7 := by nlinarith [h.2, abs_nonneg u]
    apply hn
    refine Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr ?_, Int.le_ceil_iff.mpr ?_⟩ <;> linarith
  rw [circleCutoff_zero hout, zero_smul]

theorem circleControl_smooth {F : ℝ → V} {k : ℕ∞} (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (circleControl F) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  let s := Finset.Icc ⌊-(|u| + 7)⌋ ⌈|u| + 7⌉
  let G (v : ℝ) := ∑ n ∈ s, circleCutoff (v + (n : ℝ)*16) • F (v + (n : ℝ)*16)
  have hG : ContDiff ℝ k G := by
    apply ContDiff.sum
    intro n _
    have hAffine : ContDiff ℝ k (fun v : ℝ => v + (n : ℝ)*16) := by fun_prop
    exact ((circleCutoff_smooth k).comp hAffine).smul (hF.comp hAffine)
  have hNear : Ioo (u-1) (u+1) ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
  apply hG.contDiffAt.congr_of_eventuallyEq
  exact Filter.mem_of_superset hNear fun v hv => circleControl_finite F hv

private theorem circleControl_only_center {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 4) {n : ℤ}
    (hn : n ≠ 0) : circleCutoff (u + (n : ℝ)*16) = 0 := by
  apply circleCutoff_zero
  intro h
  have h₀ : (-1 : ℝ) < n := by linarith [h.1, hu.2]
  have h₁ : (n : ℝ) < 1 := by linarith [h.2, hu.1]
  have h₀' : (-1 : ℤ) < n := by exact_mod_cast h₀
  have h₁' : n < (1 : ℤ) := by exact_mod_cast h₁
  exact hn (by omega)

theorem circleControl_eq (F : ℝ → V) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 4) :
    circleControl F u = F u := by
  unfold circleControl
  rw [tsum_eq_single 0]
  · simp only [Int.cast_zero, zero_mul, add_zero, circleCutoff_eq_one hu, one_smul]
  · intro n hn
    rw [circleControl_only_center hu hn, zero_smul]

end QG.Scalar.Laboratory
