import QG.Geometry.Constraints.LapseDecay

/-! The two boundary terms in the fixed-lapse identity have vanishing
limit, including their parameter derivatives. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_sub_of_div {f g a : Function3} {v : Vector3}
    (hf : Integrable f) (hg : Integrable g) (ha : Integrable a)
    (hc : Current v) (hv : ∀ i, Falls 10 (v i))
    (he : ∀ x, f x - g x = a x + divergence v x) :
    (∫ x, f x) - (∫ x, g x) = ∫ x, a x := by
  have hd : divergence v = fun x => f x - g x - a x :=
    funext fun x => by rw [he, add_sub_cancel_left]
  have hz := divergence_zero hc hv (by rw [hd]; exact (hf.sub hg).sub ha)
  rw [hd] at hz
  change (∫ x, (f-g) x - a x) = 0 at hz
  rw [integral_sub (hf.sub hg) ha] at hz
  rw [← integral_sub hf hg]
  exact sub_eq_zero.mp hz

theorem connFlux_decay {C : E → Metric3} {A : E → Space3 → Axis → Axis → Axis → ℝ}
    {d e : ℕ} (hC : ∀ i j, Decay d (fun y x => C y x i j))
    (hA : ∀ a i j, Decay e (fun y x => A y x a i j)) (k : Axis) :
    Decay (d+e) (fun y x => connFlux (C y x) (A y x) k) := by
  unfold connFlux
  exact (Decay.sum _ fun i _ => Decay.sum _ fun j _ => (hC i j).mul (hA k i j)).sub
    (Decay.sum _ fun i _ => Decay.sum _ fun j _ => (hC i k).mul (hA j i j))

namespace CurvatureChange

private def errors (h g : Metric3) (x : Space3) (a i j : Axis) :=
  gammaError h a i j x - gammaError g a i j x

private theorem after_subtraction {h g : Metric3} (H : RegularMetric h) (G : RegularMetric g)
    (N : Function3) (k : Axis) (x : Space3) :
    boundary h g N k x =
      (N x - 1) * flux h g k x + gradientFlux h g N k x +
      connFlux (densInv h x - 1) (connection h g x) k +
      connFlux (fun i j => kr i j) (errors h g x) k := by
  have he (i j : Axis) : (1 : Mat3) i j = kr i j := rfl
  simp only [boundary, weightedFlux, Pi.sub_apply, Pi.add_apply,
    ← flat_connFlux (H.smooth.of_le (by decide)) H.symm,
    ← flat_connFlux (G.smooth.of_le (by decide)) G.symm, flux, connFlux, connection, errors,
    gammaError, Matrix.sub_apply, he, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

variable {s : ℕ} {h g : E → Metric3} {N : E → Function3}
  (H : MetricGerm s h) (G : MetricGerm s g) (hN : WithConstant (s+2) N)
  (hN₀ : ∀ x, N 0 x = 1) (hs : ∀ᶠ y in 𝓝 0, ∀ x, (h y x).IsSymm)
  (gs : ∀ᶠ y in 𝓝 0, ∀ x, (g y x).IsSymm)
include H G hN hN₀ hs gs

set_option maxHeartbeats 450000 in
theorem boundary_decay : SurfaceDecay (fun y => boundary (h y) (g y) (N y)) := by
  intro k
  have hF : Decay 7 (fun y => flux (h y) (g y) k) :=
    connFlux_decay (C := fun y => densInv (h y)) (A := fun y => connection (h y) (g y))
      (d := 0) (e := 7) (fun i j => (H.densInv_entry i j).decay) (connection_decay H G) k
  have hg : Decay 10 (fun y x => gradientFlux (h y) (g y) (N y) k x) := by
    unfold gradientFlux
    apply Decay.sum
    intro i _
    exact Decay.mul (d := 3) (e := 7) (lapseTensor_decay H G k i) (hN.diff i).decay
  have hB := connFlux_decay (C := fun y x => densInv (h y) x - 1)
    (A := fun y => connection (h y) (g y)) (d := 3) (e := 7)
    (fun i j => (H.densInv_delta i j).decay) (connection_decay H G) k
  have hC := connFlux_decay (C := fun _ _ i j => kr i j)
    (A := fun y => errors (h y) (g y)) (d := 0) (e := 10) (fun _ _ => Decay.const _)
    (fun a i j => (H.connection_error a i j).improved.sub
      (G.connection_error a i j).improved) k
  apply (((((hN.subtract hN₀).decay.mul hF).add hg).add hB).add hC).congr
  filter_upwards [H.regular, G.regular, hs, gs] with y hy gy hsy gsy
  exact funext fun x => (after_subtraction (hy hsy) (gy gsy) _ k x).symm

end CurvatureChange
end QG.Geometry
