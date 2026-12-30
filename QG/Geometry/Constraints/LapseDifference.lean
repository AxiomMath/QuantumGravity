import QG.Geometry.Constraints.LapseFlux

/-! Exact finite difference of the ADM-subtracted lapse density.
All variations are taken with the lapse fixed. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

variable {h g : Metric3} {N : Function3}

theorem RegularMetric.adm (H : RegularMetric h) :
    Current (admVector h) ∧ ∀ x, divergence (admVector h) x = ∑ i, flatRicci h i i x := by
  let T : Vector3 := fun i => partialD (fun x => ∑ j, h x j j) i
  have hd : Current (flatDiv h) :=
    fun i => ContDiff.sum fun j _ => partialD_smooth (m := 1) (H.smooth j i) j
  have ht : Current T :=
    fun i => partialD_smooth (m := 1) (ContDiff.sum fun j _ => H.smooth j j) i
  have hv : admVector h = flatDiv h - T := by
    funext i x
    have he (j : Axis) : (fun y => h y i j) = fun y => h y j i :=
      funext fun y => (H.symm y).apply j i
    simp only [admVector, he, flatDiv, entryD, Pi.sub_apply, T]
  rw [hv]
  refine ⟨hd.sub ht, fun x => ?_⟩
  rw [flatRicci_trace H.smooth (fun y i j => (H.symm y).apply j i), hd.div_sub ht]
  rfl

namespace CurvatureChange

def weightedFlux (h g : Metric3) (N : Function3) (i : Axis) (x : Space3) :=
  N x * flux h g i x

def gradientFlux (h g : Metric3) (N : Function3) (i : Axis) (x : Space3) :=
  ∑ k, lapseTensor h g x i k * partialD N k x

def boundary (h g : Metric3) (N : Function3) :=
  weightedFlux h g N + gradientFlux h g N - (admVector h - admVector g)

def hessian (g : Metric3) (N : Function3) (x : Space3) : Mat3 :=
  Matrix.of fun i k => covHess g N i k x

def difference (h g : Metric3) (N : Function3) (x : Space3) :=
  N x * shiftCurv h g x - dot3 (lapseTensor h g x) (hessian g N x) +
    ∑ k, traceTerm h g k x * partialD N k x

def density (h : Metric3) (N : Function3) (x : Space3) :=
  N x * curvatureVolume h x - ∑ i, flatRicci h i i x

variable (H : RegularMetric h) (G : RegularMetric g) (hN : ContDiff ℝ 2 N)
include H G hN

theorem weightedFlux_smooth : Current (weightedFlux h g N) :=
  fun i => (hN.of_le (by norm_num)).mul (flux_smooth H G i)

theorem gradientFlux_smooth : Current (gradientFlux h g N) :=
  fun i => ContDiff.sum fun k _ =>
    (lapseTensor_smooth H G i k).mul (partialD_smooth (m := 1) hN k)

theorem boundary_smooth : Current (boundary h g N) :=
  ((weightedFlux_smooth H G hN).add (gradientFlux_smooth H G hN)).sub (H.adm.1.sub G.adm.1)

theorem weightedFlux_div (x : Space3) :
    divergence (weightedFlux h g N) x = N x * divergence (flux h g) x +
      ∑ i, flux h g i x * partialD N i x := by
  rw [divergence, divergence, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => partialD_mul (hN.differentiable (by decide) x)
    ((flux_smooth H G i).differentiable one_ne_zero x) _

omit H G hN in
private theorem contract_hess (h g : Metric3) (N : Function3) (x : Space3) :
    dot3 (lapseTensor h g x) (hessian g N x) =
      (∑ i, ∑ k, lapseTensor h g x i k * partialD (partialD N k) i x) -
      ∑ a, (∑ i, ∑ k, lapseTensor h g x i k * gamma3 g x a i k) * partialD N a x := by
  simp only [hessian, dot3, of_apply, covHess, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_comm (f := fun a i =>
    ∑ k, lapseTensor h g x i k * (gamma3 g x a i k * partialD N a x))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gradientFlux_div (x : Space3) :
    divergence (gradientFlux h g N) x =
      dot3 (lapseTensor h g x) (hessian g N x) -
      (∑ k, flux h g k x * partialD N k x) -
      ∑ k, traceTerm h g k x * partialD N k x := by
  have hd (i : Axis) : partialD (gradientFlux h g N i) i x =
      ∑ k, (lapseTensor h g x i k * partialD (partialD N k) i x +
        matD (lapseTensor h g) i x i k * partialD N k x) := by
    have ht (k : Axis) := (lapseTensor_smooth H G).differentiable le_rfl i k x
    have hn (k : Axis) := (partialD_smooth (m := 1) hN k).differentiable one_ne_zero x
    unfold gradientFlux
    rw [partialD_sum _ (f := fun k y => lapseTensor h g y i k * partialD N k y)
      (fun k _ => (ht k).mul (hn k))]
    exact Finset.sum_congr rfl fun k _ => by
      rw [partialD_mul (ht k) (hn k), mul_comm (partialD N k x)]
      rfl
  have he : (∑ i, ∑ k, matD (lapseTensor h g) i x i k * partialD N k x) =
      ∑ k, (∑ i, matD (lapseTensor h g) i x i k) * partialD N k x := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [contract_hess h g N]
  simp only [divergence, hd, Finset.sum_add_distrib, he, tensor_div H G, sub_mul,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Before integrating, the entire discrepancy is one divergence. -/
theorem density_sub (x : Space3) :
    density h N x - density g N x = difference h g N x + divergence (boundary h g N) x := by
  have he : curvatureVolume h x - curvatureVolume g x =
      shiftCurv h g x + divergence (flux h g) x := by
    rw [curvatureVolume_sub_eq H.smooth G.smooth H.symm G.symm H.pos G.pos x]
    simp only [shiftCurv, dot3, Matrix.sub_apply, Matrix.of_apply]
    rw [add_right_comm]
    rfl
  have hw := weightedFlux_smooth H G hN
  have hd := gradientFlux_smooth H G hN
  rw [boundary, (hw.add hd).div_sub (H.adm.1.sub G.adm.1), hw.div_add hd,
    H.adm.1.div_sub G.adm.1, H.adm.2, G.adm.2, weightedFlux_div H G hN, gradientFlux_div H G hN]
  unfold density difference
  linear_combination (N x) * he

end CurvatureChange
end QG.Geometry
