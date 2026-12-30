import QG.Geometry.Constraints.FrameConstraints
import QG.Geometry.Constraints.FrameParallel
import QG.Geometry.Constraints.MomentumCurrent

/-! The C¹ currents used below and elementary divergence identities. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry
open ScalarModel

def Current (v : Vector3) : Prop := ∀ i, ContDiff ℝ 1 (v i)

namespace Current

variable {u v : Vector3}

theorem add (hu : Current u) (hv : Current v) : Current (u + v) :=
  fun i => (hu i).add (hv i)

theorem sub (hu : Current u) (hv : Current v) : Current (u - v) :=
  fun i => (hu i).sub (hv i)

theorem scale (hu : Current u) (r : ℝ) : Current (r • u) :=
  fun i => contDiff_const.mul (hu i)

theorem div_add (hu : Current u) (hv : Current v) (x : Space3) :
    divergence (u+v) x = divergence u x + divergence v x := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply, partialD, fderiv_add ((hu i).differentiable one_ne_zero x)
      ((hv i).differentiable one_ne_zero x), _root_.add_apply]

theorem div_sub (hu : Current u) (hv : Current v) (x : Space3) :
    divergence (u-v) x = divergence u x - divergence v x := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.sub_apply, partialD, fderiv_sub ((hu i).differentiable one_ne_zero x)
      ((hv i).differentiable one_ne_zero x), _root_.sub_apply]

end Current

theorem div_scale (r : ℝ) (v : Vector3) (x : Space3) :
    divergence (r • v) x = r * divergence v x := by
  unfold divergence
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (partialD_scale r (v i) i) x

theorem gravCurrent_smooth {v : Function3} {e : Metric3} {Ω : Axis → Metric3} {ψ : SpinField}
    (hv : ContDiff ℝ 1 v) (he : MatSmooth 1 e) (hΩ : ∀ i, MatSmooth 1 (Ω i))
    (hψ : SpinSmooth 2 ψ) : Current (gravCurrent v e Ω ψ) := by
  intro i
  rw [funext (gravCurrent_eq_density v e Ω ψ i)]
  exact ContDiff.sum fun j _ => spinPair_smooth (hψ.of_le (by decide))
    (bivectorDensity_smooth hv he i j) (covSpin_smooth hΩ hψ j)

def witCurrent (c : Constants) (h F e P : Metric3) (ψ : SpinField) : Vector3 :=
  gravCurrent (fun x => Real.sqrt (h x).det) e (omega h F e) ψ +
    (c.gamma/2) • momCurrent P F ψ

theorem witCurrent_smooth (c : Constants) {h F e P : Metric3} {ψ : SpinField}
    (H : OrthoFrame h F e) (hv : ContDiff ℝ 1 (fun x => Real.sqrt (h x).det))
    (hp : MatSmooth 1 P) (hψ : SpinSmooth 2 ψ) :
    Current (witCurrent c h F e P ψ) :=
  (gravCurrent_smooth hv (H.frame.of_le (by decide)) H.smooth_omega hψ).add
    (Current.scale (momCurrent_smooth hp (H.coframe.of_le (by decide)) (hψ.of_le (by decide))) _)

end QG.Geometry
