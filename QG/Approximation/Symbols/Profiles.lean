import QG.Approximation.Symbols.Shells
import QG.Approximation.Symbols.Aperture

/-! Annular real even profiles on the Fourier side. Smoothness is required only away from the origin before the inner radial cutoff is applied. -/

noncomputable section
open Set Filter Metric NormedSpace
open scoped ContDiff Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel

structure Profile where
  value : Space3 → ℝ
  smooth : ∀ k, k ≠ 0 → ContDiffAt ℝ ∞ value k
  even : ∀ k, value (-k) = value k

namespace Profile
variable (f : Profile) {p : Space3} {B : ℝ}

def radial (d : ℕ) (r : ℝ) : Profile where
  value := halfProfile d r
  smooth k hk := by
    have h : ContDiffAt ℝ ∞ (fun x : Space3 => ‖x‖) k := contDiffAt_id.norm ℝ hk
    exact (((h.log (norm_ne_zero_iff.mpr hk)).sub contDiffAt_const).pow d).div
      ((h.pow 3).sqrt (by dsimp; positivity)) (by dsimp; positivity)
  even k := by simp [halfProfile]

def narrow (δ : ℝ) (p : Space3) : Profile where
  value k := aperture δ p k * f.value k
  smooth k hk := (aperture_smooth δ p hk).mul (f.smooth k hk)
  even k := by rw [f.even,aperture_even]

def polarized (w : Space3) (i j : Axis) : Profile where
  value k := f.value k * screen (normalize k) w i j
  smooth k hk := (f.smooth k hk).mul
    ((screen_smooth w i j).contDiffAt.comp k (normalized_smooth hk))
  even k := by rw [f.even,normalize_neg,screen_even]

def valueAt (B : ℝ) (p k : Space3) := shell B p k * f.value k

theorem regular (hb : 0 < B) (hp : p ≠ 0) : ContDiff ℝ ∞ (f.valueAt B p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    have h : f.valueAt B p =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0:Space3) (show 0 < ‖p‖/(2*B) by positivity)] with y hy
      rw [mem_ball,dist_zero_right] at hy
      rw [valueAt,shell_small hb hp hy.le,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq h
  exact (shell_smooth B p).contDiffAt.mul (f.smooth k hk)

theorem compact (hb : 0 < B) (hp : p ≠ 0) :
    HasCompactSupport fun k => (f.valueAt B p k : ℂ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space3) (2*B*‖p‖))
  intro x hx
  have he : shell B p x ≠ 0 := by
    intro hz
    exact hx (by simp [valueAt,hz])
  rw [mem_closedBall,dist_zero_right]
  exact (shell_support hb hp he).2

def frequencyTest (hb : 0 < B) (hp : p ≠ 0) : SpectrumTest :=
  (f.compact hb hp).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (f.regular hb hp))

def test (hb : 0 < B) (hp : p ≠ 0) := synthesize (f.frequencyTest hb hp)

theorem test_value (hb : 0 < B) (hp : p ≠ 0) (k : Space3) :
    analyze (f.test hb hp) k = (f.valueAt B p k : ℂ) := by
  have h : Reality (f.frequencyTest hb hp) := by
    intro x
    change conj (f.valueAt B p (-x) : ℂ) = ↑(f.valueAt B p x)
    rw [Complex.conj_ofReal,valueAt,valueAt,f.even,shell_even]
  rw [test,analyze_synthesize h]
  rfl

end Profile
end QG.Approximation
