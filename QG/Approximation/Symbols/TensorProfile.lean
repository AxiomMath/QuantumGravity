import QG.Approximation.Symbols.Profiles

/-! Synthesis of the trace-free tensor from a smooth even annular multiplier, including the divergence equation on real Schwartz functions. -/

noncomputable section
open NormedSpace Finset
open scoped InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

namespace Profile
variable (f : Profile) {p : Space3} {B : ℝ} (hb : 0 < B) (hp : p ≠ 0) (w : Space3)

theorem polarized_value (k : Space3) (i j : Axis) :
    analyze ((f.polarized w i j).test hb hp) k =
      (f.valueAt B p k : ℂ) * ↑(screen (normalize k) w i j) := by
  rw [test_value]
  simp only [valueAt,polarized,Complex.ofReal_mul,mul_assoc]

theorem polarized_symm (i j : Axis) :
    (f.polarized w i j).test hb hp = (f.polarized w j i).test hb hp := by
  apply analyze_injective
  ext k
  rw [polarized_value,polarized_value,screen_symm]

include hb hp in
theorem zero_at_origin : f.valueAt B p 0 = 0 := by
  rw [valueAt,shell_small hb hp (by rw [norm_zero]; positivity),zero_mul]

theorem polarized_trace :
    ∑ i, (f.polarized w i i).test hb hp = 0 := by
  apply analyze_injective
  rw [map_sum,map_zero]
  ext k
  rw [_root_.sum_apply]
  simp_rw [polarized_value]
  rw [← mul_sum,← Complex.ofReal_sum]
  by_cases hk : k = 0
  · rw [hk,f.zero_at_origin hb hp,Complex.ofReal_zero,zero_mul]; rfl
  rw [screen_trace (norm_normalize hk),Complex.ofReal_zero,mul_zero]
  rfl

theorem polarized_div (j : Axis) :
    ∑ i, testD i ((f.polarized w i j).test hb hp) = 0 := by
  apply analyze_injective
  rw [map_sum,map_zero]
  ext k
  have h : ∑ i, k i * screen (normalize k) w i j = 0 := by
    by_cases hk : k = 0
    · simp [hk]
    calc
      _ = ‖k‖ * ∑ i, (normalize k) i * screen (normalize k) w i j := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_assoc]
        exact congrArg (fun z : Space3 => z i * screen (normalize k) w i j)
          (norm_smul_normalize k).symm
      _ = 0 := by rw [screen_transverse (norm_normalize hk),mul_zero]
  rw [_root_.sum_apply]
  calc
    _ = Complex.I * ↑(f.valueAt B p k) * ↑(∑ i, k i * screen (normalize k) w i j) := by
      rw [Complex.ofReal_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [analyze_deriv,polarized_value,Complex.ofReal_mul]
      simp only [axis,EuclideanSpace.inner_single_right,one_mul,conj_trivial]
      ring
    _ = _ := by rw [h,Complex.ofReal_zero,mul_zero]; rfl

def tensorTest : TT :=
  ⟨fun i j => (f.polarized w i j).test hb hp, Submodule.subset_span (by
    refine ⟨f.polarized_symm hb hp w,fun x => ?_,fun j x => ?_⟩
    · rw [← _root_.sum_apply,f.polarized_trace hb hp w]
      rfl
    exact (_root_.sum_apply _ _ x).symm.trans (congrArg (fun y : Test => y x)
      (f.polarized_div hb hp w j)))⟩

theorem tensor_value (k : Space3) (i j : Axis) :
    analyze ((f.tensorTest hb hp w).val i j) k =
      (f.valueAt B p k : ℂ) * ↑(screen (normalize k) w i j) :=
  f.polarized_value hb hp w k i j

end Profile
end QG.Approximation
