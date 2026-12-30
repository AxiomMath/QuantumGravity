import QG.Geometry.Constraints.Momentum

/-! The flat Ricci operator in the prescribed gauge. The sign is for
R(X,Y)=[∇_X,∇_Y]−∇_[X,Y]. The scalar trace is the full linear ADM
divergence, including the pure-trace direction. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

def flatGamma (h : Metric3) (a i j : Axis) : Function3 := fun x =>
  (entryD h i a j x + entryD h j a i x - entryD h a i j x) / 2

def flatRicci (h : Metric3) (i j : Axis) : Function3 := fun x =>
  ∑ k, (partialD (flatGamma h k i j) k x - partialD (flatGamma h k i k) j x)

theorem flatGamma_diff {h : Metric3} (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (a i j : Axis) : Differentiable ℝ (flatGamma h a i j) := by
  have hd (a i j : Axis) : Differentiable ℝ (entryD h a i j) :=
    (partialD_smooth (m := 1) (hh i j) a).differentiable (by simp)
  unfold flatGamma
  simp only [div_eq_mul_inv]
  exact (((hd i a j).fun_add (hd j a i)).fun_sub (hd a i j)).mul_const _

theorem partialD_flatGamma {h : Metric3} (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (a i j k : Axis) (x : Space3) :
    partialD (flatGamma h a i j) k x =
      (partialD (entryD h i a j) k x + partialD (entryD h j a i) k x -
        partialD (entryD h a i j) k x) / 2 := by
  have hd (b l m : Axis) : DifferentiableAt ℝ (entryD h b l m) x :=
    (partialD_smooth (m := 1) (hh l m) b).differentiable (by simp) x
  have h₁ := (hd i a j).fun_add (hd j a i)
  have h₂ := h₁.fun_sub (hd a i j)
  unfold flatGamma
  simp [partialD, div_eq_mul_inv, fderiv_mul_const h₂, fderiv_fun_sub h₁ (hd a i j),
    fderiv_fun_add (hd i a j) (hd j a i)]
  exact mul_comm _ _

def flatDiv (h : Metric3) (j : Axis) : Function3 := fun x => ∑ k, entryD h k k j x

theorem partialD_flatDiv {h : Metric3} (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (i j : Axis) (x : Space3) :
    partialD (flatDiv h j) i x = ∑ k, partialD (entryD h i k j) k x := by
  unfold flatDiv
  rw [partialD_sum _ (f := fun k => entryD h k k j)
    (fun k _ => (partialD_smooth (m := 1) (hh k j) k).differentiable (by simp) x)]
  exact Finset.sum_congr rfl fun k _ => congrFun (partialD_comm (hh k j) k i) x

theorem partialD_trace {h : Metric3} (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (i j : Axis) (x : Space3) :
    partialD (partialD (fun y => ∑ k, h y k k) i) j x =
      ∑ k, partialD (entryD h i k k) j x := by
  have he (x : Space3) :
      partialD (fun y => ∑ k, h y k k) i x = ∑ k, entryD h i k k x :=
    partialD_sum _ (f := fun k y => h y k k) (fun k _ => (hh k k).differentiable (by simp) x) i
  rw [funext he]
  exact partialD_sum _ (f := fun k => entryD h i k k)
    (fun k _ => (partialD_smooth (m := 1) (hh k k) i).differentiable (by simp) x) j

theorem flatRicci_formula {h : Metric3} (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (hs : ∀ x i j, h x i j = h x j i) (i j : Axis) (x : Space3) :
    flatRicci h i j x =
      (partialD (flatDiv h j) i x + partialD (flatDiv h i) j x - grad2 (fun y => h y i j) x -
        partialD (partialD (fun y => ∑ k, h y k k) i) j x) / 2 := by
  rw [partialD_flatDiv hh, partialD_flatDiv hh, partialD_trace hh]
  have he (k : Axis) : entryD h k k i = entryD h k i k := by
    unfold entryD
    rw [show (fun y => h y k i) = (fun y => h y i k) from funext fun y => hs y k i]
  simp only [flatRicci, grad2, partialD_flatGamma hh, he, ← sub_div, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, add_sub_cancel_right]
  rfl

theorem flatRicci_trace {h : Metric3} (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (hs : ∀ x i j, h x i j = h x j i) (x : Space3) :
    ∑ i, flatRicci h i i x =
      (∑ i, partialD (flatDiv h i) i x) - grad2 (fun y => ∑ i, h y i i) x := by
  have ht : (∑ i, grad2 (fun y => h y i i) x) = grad2 (fun y => ∑ i, h y i i) x := by
    simp only [grad2, partialD_trace hh]
    exact Finset.sum_comm
  simp only [flatRicci_formula hh hs, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ht]
  rw [← show grad2 (fun y => ∑ i, h y i i) x =
    ∑ i, partialD (partialD (fun y => ∑ k, h y k k) i) i x from rfl]
  ring

theorem metric_smooth₂ (c : Constants) (z : Label) {p : Potentials}
    (hu : ContDiff ℝ 2 p.u) (i j : Axis) :
    ContDiff ℝ 2 (fun x => metric c z p x i j) :=
  ((contDiff_const.add hu).mul contDiff_const).add
    (contDiff_const.mul ((z.1.1.val i j).smooth 2))

theorem flatDiv_metric (c : Constants) (z : Label) {p : Potentials}
    (hu : Differentiable ℝ p.u) (j : Axis) :
    flatDiv (metric c z p) j = partialD p.u j := by
  funext x
  simp only [flatDiv, entryD, metric_partial c z p x (hu x)]
  simp [kr, Finset.sum_add_distrib, ← Finset.mul_sum, (tt_spec z.1.1).2.2]

theorem linear_curvature (c : Constants) (z : Label) {p : Potentials}
    (hu : ContDiff ℝ 2 p.u) (x : Space3) :
    ∑ i, flatRicci (metric c z p) i i x = -2 * grad2 p.u x := by
  rw [flatRicci_trace (metric_smooth₂ c z hu) (metric_symmetric c z p)]
  simp only [grad2, flatDiv_metric c z (hu.differentiable (by simp)), trace_metric, partialD_scale,
    ← Finset.mul_sum]
  have he (i : Axis) : partialD (fun y => 1 + p.u y) i = partialD p.u i := by
    funext y
    simp only [partialD, fderiv_const_add]
  simp only [he]
  ring

end QG.Geometry
