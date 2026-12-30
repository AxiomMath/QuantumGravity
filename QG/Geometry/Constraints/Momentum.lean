import QG.Geometry.Constraints.OneForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Momentum constraint in divergence form with the weight-one connection and active
translation sign of the exposition. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace QG.Geometry
open ScalarModel

theorem partialD_smooth {f : Function3} {m : ℕ} (h : ContDiff ℝ (m+1 : ℕ) f) (i : Axis) :
    ContDiff ℝ m (partialD f i) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem partialD_comm {f : Function3} (h : ContDiff ℝ 2 f) (i j : Axis) :
    partialD (partialD f i) j = partialD (partialD f j) i := by
  funext x
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have hf := (hd.differentiable one_ne_zero) x
  have hsym := (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  unfold partialD
  simp [fderiv_clm_apply hf (differentiableAt_const _)]
  exact hsym _ _

theorem testD_comm (f : Test) (i j : Axis) : testD i (testD j f) = testD j (testD i f) := by
  ext x
  exact congrFun (partialD_comm (by simpa using f.smooth 2) j i) x

/-- The generator of spatial translations stays inside the TT subspace. -/
def ttD (i : Axis) (q : TT) : TT := by
  refine ⟨fun a b => testD i (q.val a b), Submodule.subset_span ?_⟩
  change (∀ a b, testD i (q.val a b) = testD i (q.val b a)) ∧
    (∀ x, ∑ a, testD i (q.val a a) x = 0) ∧
    ∀ b x, ∑ a, testD a (testD i (q.val a b)) x = 0
  refine ⟨fun a b => by rw [(tt_spec q).1 a b], fun x => ?_, fun b x => ?_⟩
  · rw [← sum_apply, ← map_sum, tt_trace, map_zero]
    rfl
  · simp_rw [testD_comm _ _ i, ← sum_apply, ← map_sum, tt_div, map_zero]
    rfl

def sliceD (i : Axis) (v : Slice) : Slice := (ttD i v.1, testD i v.2)

theorem momentum_flat (z : Label) (i : Axis) : momentum3 z i = -flat z.2 (sliceD i z.1) := rfl

def entryD (h : Metric3) (a i j : Axis) : Function3 := partialD (fun y => h y i j) a

theorem partialD_mul {f g : Function3} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Axis) :
    partialD (fun y => f y * g y) i x = f x * partialD g i x + g x * partialD f i x := by
  simp [partialD, fderiv_fun_mul hf hg]

theorem metric_diff (c : Constants) (z : Label) {p : Potentials} (hp : RegularPotential p)
    (i j : Axis) : Differentiable ℝ (fun y => metric c z p y i j) :=
  (((hp.1 1).differentiable (by simp)).const_add 1 |>.mul_const _).add
    ((z.1.1.val i j).differentiable.const_mul _)

theorem piTensor_diff (c : Constants) (z : Label) {p : Potentials} (hp : RegularPotential p)
    (i j : Axis) : Differentiable ℝ (fun y => piTensor c z p y i j) := by
  have hd (k l : Axis) : Differentiable ℝ (partialD (p.Y k) l) :=
    (partialD_smooth (m := 1) (hp.2.1 k 2) l).differentiable (by simp)
  simp only [piTensor, Matrix.of_apply, div_eq_mul_inv]
  exact ((((z.2.1.val i j).differentiable.mul_const _).add (hd j i)).add (hd i j)).sub
    ((Differentiable.fun_sum fun k _ => hd k k).const_mul _)

/-- Lowering the connection index, before summing against the momentum. -/
theorem lower_gamma {h : Metric3} {x : Space3} (hu : IsUnit (h x).det) (i k l : Axis) :
    ∑ j, h x i j * gamma3 h x j k l =
      (entryD h k i l x + entryD h l i k x - entryD h i k l x) / 2 := by
  simp only [gamma3, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hu]
  simp [Matrix.one_apply, entryD]

theorem contracted_gamma {h P : Metric3} {x : Space3} (hu : IsUnit (h x).det)
    (hs : ∀ k l, P x k l = P x l k) (i : Axis) :
    (∑ j, h x i j * ∑ k, ∑ l, gamma3 h x j k l * P x k l) =
      (∑ k, ∑ l, P x l k * entryD h k i l x) -
      (∑ k, ∑ l, P x k l * entryD h i k l x) / 2 := by
  have he :
      (∑ j, h x i j * ∑ k, ∑ l, gamma3 h x j k l * P x k l) =
      ∑ k, ∑ l, P x k l * ((entryD h k i l x + entryD h l i k x - entryD h i k l x) / 2) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp_rw [← mul_assoc, ← Finset.sum_mul, lower_gamma hu]
    exact mul_comm _ _
  have switch : (∑ k, ∑ l, P x k l * entryD h l i k x) =
      ∑ k, ∑ l, P x l k * entryD h k i l x := Finset.sum_comm
  have symm : (∑ k, ∑ l, P x k l * entryD h k i l x) =
      ∑ k, ∑ l, P x l k * entryD h k i l x :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs k l]
  rw [he]
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_sub, mul_add,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, switch, symm]
  ring

def momentumVector (h P : Metric3) (i k : Axis) : Function3 :=
  fun y => ∑ j, h y i j * P y j k

def divergence (v : Vector3) : Function3 := fun x => ∑ k, partialD (v k) k x

theorem momentumVector_div {h P : Metric3} {x : Space3} (hu : IsUnit (h x).det)
    (hs : ∀ k l, P x k l = P x l k)
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hP : ∀ i j, DifferentiableAt ℝ (fun y => P y i j) x) (i : Axis) :
    divergence (momentumVector h P i) x =
      (∑ j, h x i j * (∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l))) +
      (∑ k, ∑ l, P x k l * entryD h i k l x) / 2 := by
  have hd (k : Axis) : partialD (momentumVector h P i k) k x =
      ∑ j, (h x i j * entryD P k j k x + P x j k * entryD h k i j x) := by
    unfold momentumVector
    rw [partialD_sum _ (f := fun j y => h y i j * P y j k)
      (fun j _ => (hh i j).fun_mul (hP j k))]
    exact Finset.sum_congr rfl fun j _ => partialD_mul (hh i j) (hP j k) _
  unfold divergence
  simp only [hd, Finset.sum_add_distrib, mul_add]
  rw [contracted_gamma hu hs, Finset.sum_comm]
  simp only [Finset.mul_sum]
  ring

theorem momentum_divergence {c : Constants} {z : Label} {p : Potentials}
    (hc : Constraints c z p) (hp : RegularPotential p) (i : Axis) (x : Space3) :
    2 * divergence (momentumVector (metric c z p) (piTensor c z p) i) x =
      canonicalDensity c z p (sliceD i z.1) (partialD p.u i) x := by
  rw [momentumVector_div (isUnit_iff_ne_zero.mpr (metric_det_pos hc x).ne')
    (piTensor_symmetric c z p x) (fun a b => metric_diff c z hp a b x)
    (fun a b => piTensor_diff c z hp a b x)]
  have hE (k l : Axis) : entryD (metric c z p) i k l x =
      partialD p.u i x * kr k l + c.kappa * (sliceD i z.1).1.val k l x := by
    rw [entryD, metric_partial c z p x ((hp.1 1).differentiable (by simp) x), mul_comm (kr k l)]
    rfl
  simp only [hE, canonicalDensity]
  have hB := (hc x).2.2 i
  unfold entryD
  change _ = z.2.2 x * partialD z.1.2 i x + _
  linear_combination -hB

theorem momentum_volume {c : Constants} {z : Label} {p : Potentials} (hc : Constraints c z p)
    (hp : RegularPotential p) (hn : potentialNorm p < ∞) (i : Axis) :
    let v := momentumVector (metric c z p) (piTensor c z p) i
    Integrable (divergence v) ∧ 2 * (∫ x, divergence v x) = -momentum3 z i := by
  obtain ⟨hi, he⟩ := one_form c z hp hn (sliceD i z.1) (partialD p.u i)
  rw [← funext (momentum_divergence hc hp i)] at hi he
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp hi,
    ?_⟩
  rw [← integral_const_mul, he, momentum_flat, neg_neg]

end QG.Geometry
