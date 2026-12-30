import QG.Geometry.Constraints.LapseDifference
import QG.Geometry.Constraints.SurfaceDecay

/-! Analytic decay of the two-metric integrand and its surface terms. -/

noncomputable section
open Matrix Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h g : E → Metric3} {N : E → Function3}

theorem MetricGerm.densInv_entry (H : MetricGerm s h) (i j : Axis) :
    WithConstant (s+2) (fun y x => densInv (h y) x i j) :=
  H.density.mul (H.inverse i j)

theorem MetricGerm.densInv_delta (H : MetricGerm s h) (i j : Axis) :
    SobGerm (s+2) 0 false (fun y x => densInv (h y) x i j - kr i j) :=
  (H.densInv_entry i j).subtract fun x => by
    simp [densInv, H.origin, Matrix.one_apply, kr]

namespace CurvatureChange
set_option maxHeartbeats 600000
variable (H : MetricGerm s h) (G : MetricGerm s g)
  (hN : WithConstant (s+2) N)

include H G

theorem ratio_delta : SobGerm (s+2) 0 false (fun y x => ratio (h y) (g y) x - 1) := by
  simp only [ratio, div_eq_mul_inv]
  exact (H.density.mul G.inv_density).subtract fun x => by simp [H.origin, G.origin]

theorem delta (i j : Axis) :
    SobGerm (s+2) 0 false (fun y x => (densInv (h y) x - densInv (g y) x) i j) :=
  ((H.densInv_delta i j).sub (G.densInv_delta i j)).congr
    (.of_forall fun _ => funext fun _ => sub_sub_sub_cancel_right ..)

theorem lapseTensor_decay (i j : Axis) :
    Decay 3 (fun y x => lapseTensor (h y) (g y) x i j) :=
  ((delta H G i j).add ((ratio_delta H G).mul_right (G.densInv_entry i j))).decay

theorem defect_decay (i j : Axis) :
    Decay 3 (fun y x => defect (h y) (g y) x i j) := by
  apply ((delta H G i j).sub ((ratio_delta H G).mul_right (G.densInv_entry i j))).decay.congr
  exact .of_forall fun y => funext fun x => by
    simp only [defect, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem connection_decay (a i j : Axis) :
    Decay 7 (fun y x => connection (h y) (g y) x a i j) :=
  ((H.connection a i j).sub (G.connection a i j)).decay

theorem shiftCurv_decay : Decay 14 (fun y => shiftCurv (h y) (g y)) := by
  have hA (a i j : Axis) := connection_decay H G a i j
  have hK (i j k l : Axis) := ((hA k j l).mul (hA l i k)).sub ((hA k k l).mul (hA l i j))
  have hR : Decay 14 (fun y x => dot3 (densInv (h y) x - densInv (g y) x)
      (Matrix.of (ricci3 (g y) x))) := by
    unfold dot3
    apply Decay.sum
    intro i _
    apply Decay.sum
    intro j _
    exact Decay.mul (d := 3) (e := 11) (delta H G i j).decay (G.ricci i j).decay
  have hB : Decay 14 (fun y x => connBulk (densInv (h y) x) (connection (h y) (g y) x)) := by
    unfold connBulk
    apply Decay.sum
    intro i _
    apply Decay.sum
    intro j _
    apply Decay.mul (d := 0) (e := 14) (H.densInv_entry i j).decay
    apply Decay.sum
    intro k _
    apply Decay.sum
    exact fun l _ => hK i j k l
  exact hR.add hB

include hN in
theorem difference_decay : Decay 14 (fun y => difference (h y) (g y) (N y)) := by
  have hh (i k : Axis) : SobGerm s 2 false (fun y => covHess (g y) (N y) i k) :=
    ((hN.diff k).diff i).sub (SobGerm.sum _ fun a _ =>
      (((G.connection a i k).down.mul (hN.diff a).down).of_quadratic))
  have hu : Decay 14 (fun y x => dot3 (lapseTensor (h y) (g y) x) (hessian (g y) (N y) x)) := by
    unfold dot3
    apply Decay.sum
    intro i _
    apply Decay.sum
    exact fun k _ => Decay.mul (d := 3) (e := 11) (lapseTensor_decay H G i k) (hh i k).decay
  have ht (k : Axis) : Decay 10 (fun y => traceTerm (h y) (g y) k) := by
    unfold traceTerm
    apply Decay.sum
    intro i _
    apply Decay.mul (d := 3) (e := 7) (defect_decay H G i k)
    apply Decay.sum
    exact fun j _ => connection_decay H G j i j
  have h₁ := hN.decay.mul (shiftCurv_decay H G)
  have h₂ := Decay.sum Finset.univ (u := fun k y x =>
    traceTerm (h y) (g y) k x * partialD (N y) k x)
    (fun k _ => ((ht k).mul (hN.diff k).decay).weaken (by decide : 14 ≤ 10+7))
  exact (h₁.sub hu).add h₂

end CurvatureChange
end QG.Geometry
