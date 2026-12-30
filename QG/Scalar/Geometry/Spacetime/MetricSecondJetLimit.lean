import QG.Scalar.Geometry.Spacetime.SpatialCurvatureL2
import QG.Geometry.Constraints.TranslateEquations

/-! The spatial scalar curvature is continuous in the ordered spatial
metric two-jet at each point with nonzero determinant. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

private theorem det_smooth {H : Metric3} (hH : MatSmooth 1 H) :
    ContDiff ℝ 1 (fun y => (H y).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hH (σ i) i)

private theorem inverse_differentiableAt {H : Metric3} (hH : MatSmooth 1 H)
    {x : Space3} (hx : (H x).det ≠ 0) (i j : Axis) :
    DifferentiableAt ℝ (fun y => (H y)⁻¹ i j) x := by
  rw [show (fun y => (H y)⁻¹ i j) = fun y =>
      (H y).det⁻¹ * ((H y).updateRow j (Pi.single i 1)).det by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]]
  refine (((det_smooth hH).differentiable one_ne_zero x).inv hx).mul
    ((det_smooth (H := fun y => (H y).updateRow j (Pi.single i 1)) ?_).differentiable one_ne_zero x)
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne ha] using hH a b

private theorem matD_inv_at {H : Metric3} (hH : MatSmooth 1 H)
    {x : Space3} (hx : (H x).det ≠ 0) (k : Axis) :
    matD (fun y => (H y)⁻¹) k x = -((H x)⁻¹ * matD H k x * (H x)⁻¹) := by
  have hprod : matD H k x * (H x)⁻¹ + H x * matD (fun y => (H y)⁻¹) k x = 0 := by
    have hE : (fun y => H y * (H y)⁻¹) =ᶠ[𝓝 x] (fun _ => (1 : Mat3)) := by
      filter_upwards [(det_smooth hH).continuous.continuousAt.eventually_ne hx] with y hy
      exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
    ext i j
    have hz : partialD (fun y => (H y * (H y)⁻¹) i j) k x = 0 := by
      have he : (fun y => (H y * (H y)⁻¹) i j) =ᶠ[𝓝 x] (fun _ => (1 : Mat3) i j) :=
        hE.mono (fun y hy => congrFun (congrFun hy i) j)
      rw [partialD, he.fderiv_eq]
      simp
    have hd (i j : Axis) := hH.differentiable le_rfl i j x
    have hi (i j : Axis) := inverse_differentiableAt hH hx i j
    simp only [Matrix.add_apply, Matrix.mul_apply, matD_apply, Matrix.zero_apply] at ⊢ hz
    rw [partialD_sum _ (f := fun a y => H y i a * (H y)⁻¹ a j)
      (fun a _ => (hd i a).mul (hi a j)), Finset.sum_congr rfl
        (fun a _ => partialD_mul (hd i a) (hi a j) k), Finset.sum_add_distrib] at hz
    simpa only [mul_comm ((H x)⁻¹ _ _), add_comm] using hz
  calc
    _ = (H x)⁻¹ * (H x * matD (fun y => (H y)⁻¹) k x) := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx), Matrix.one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right hprod, mul_neg, Matrix.mul_assoc]

private theorem partialD_gamma_at {H : Metric3} (hH : MatSmooth 2 H)
    {x : Space3} (hx : (H x).det ≠ 0) (k a i j : Axis) :
    partialD (fun y => gamma3 H y a i j) k x =
      ∑ b, ((H x)⁻¹ a b * partialD (flatGamma H b i j) k x +
        (-( (H x)⁻¹ * matD H k x * (H x)⁻¹)) a b * flatGamma H b i j x) := by
  have hi (b : Axis) := inverse_differentiableAt (hH.of_le (by decide)) hx a b
  rw [show (fun y => gamma3 H y a i j) = _ from funext (gamma_formula H a i j),
    partialD_sum _ (f := fun b y => (H y)⁻¹ a b * flatGamma H b i j y)
      (fun b _ => (hi b).mul (flatGamma_diff hH b i j x))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [partialD_mul (hi b) (flatGamma_diff hH b i j x), mul_comm (flatGamma H b i j x)]
  change _ + matD (fun y => (H y)⁻¹) k x a b * _ = _
  rw [matD_inv_at (hH.of_le (by decide)) hx]

theorem scalar3_tendsto_of_metric_jet {H : ℕ → Metric3} {G : Metric3} {x : Space3}
    (hH : ∀ n, MatSmooth 2 (H n)) (hG : MatSmooth 2 G) (hx : (G x).det ≠ 0)
    (h₀ : ∀ i j, Tendsto (fun n => H n x i j) atTop (𝓝 (G x i j)))
    (h₁ : ∀ k i j, Tendsto (fun n => entryD (H n) k i j x) atTop (𝓝 (entryD G k i j x)))
    (h₂ : ∀ k l i j, Tendsto (fun n => partialD (entryD (H n) l i j) k x)
      atTop (𝓝 (partialD (entryD G l i j) k x))) :
    Tendsto (fun n => scalar3 (H n) x) atTop (𝓝 (scalar3 G x)) := by
  have hMat : Tendsto (fun n => H n x) atTop (𝓝 (G x)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h₀ i)
  have hInv : Tendsto (fun n => (H n x)⁻¹) atTop (𝓝 ((G x)⁻¹)) := by
    apply (continuousAt_matrix_inv (G x) ?_).tendsto.comp hMat
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hx
  have hDet := continuous_id.matrix_det.continuousAt.tendsto.comp hMat
  have hNZ : ∀ᶠ n in atTop, (H n x).det ≠ 0 := hDet.eventually_ne hx
  have hI (i j : Axis) := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hInv i) j)
  have hF (a i j : Axis) : Tendsto (fun n => flatGamma (H n) a i j x)
      atTop (𝓝 (flatGamma G a i j x)) :=
    (((h₁ i a j).add (h₁ j a i)).sub (h₁ a i j)).div_const 2
  have hFd (k a i j : Axis) : Tendsto (fun n => partialD (flatGamma (H n) a i j) k x)
      atTop (𝓝 (partialD (flatGamma G a i j) k x)) := by
    simp only [partialD_flatGamma (hH _) a i j k x, partialD_flatGamma hG a i j k x]
    exact (((h₂ k i a j).add (h₂ k j a i)).sub (h₂ k a i j)).div_const 2
  have hId (k a b : Axis) : Tendsto
      (fun n => (-( (H n x)⁻¹ * matD (H n) k x * (H n x)⁻¹)) a b)
      atTop (𝓝 ((-( (G x)⁻¹ * matD G k x * (G x)⁻¹)) a b)) := by
    simp only [Matrix.neg_apply, Matrix.mul_apply, matD_apply]
    exact (tendsto_finsetSum _ fun l _ =>
      (tendsto_finsetSum _ fun r _ => (hI a r).mul (h₁ k r l)).mul (hI l b)).neg
  have hΓ (a i j : Axis) : Tendsto (fun n => gamma3 (H n) x a i j) atTop (𝓝 (gamma3 G x a i j)) := by
    simp only [gamma_formula]
    exact tendsto_finsetSum _ fun b _ => (hI a b).mul (hF b i j)
  have hΓd (k a i j : Axis) : Tendsto (fun n => partialD (fun y => gamma3 (H n) y a i j) k x)
      atTop (𝓝 (partialD (fun y => gamma3 G y a i j) k x)) := by
    rw [partialD_gamma_at hG hx]
    refine (tendsto_finsetSum _ fun b _ =>
      ((hI a b).mul (hFd k b i j)).add ((hId k a b).mul (hF b i j))).congr' ?_
    exact hNZ.mono fun n hn => (partialD_gamma_at (hH n) hn k a i j).symm
  unfold scalar3 ricci3
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (hI i j).mul (tendsto_finsetSum _ fun k _ => ((hΓd k k i j).sub (hΓd j k i k)).add
      (tendsto_finsetSum _ fun l _ => ((hΓ k k l).mul (hΓ l i j)).sub ((hΓ k j l).mul (hΓ l i k))))

end QG.Scalar.Geometry
