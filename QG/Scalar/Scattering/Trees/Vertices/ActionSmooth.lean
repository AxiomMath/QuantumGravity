import QG.Canonical.Scattering
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! Joint differentiability for the Euler and Lagrangian coefficients. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smooth_matrix_entry {f : X → CTensor} {x : X}
    (h : ContDiffAt ℝ ∞ f x) (i j : Index) :
    ContDiffAt ℝ ∞ (fun y => f y i j) x :=
  (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp x h

theorem smooth_matrix_of {f : X → Index → Index → ℂ} {x : X}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => f y i j) x) :
    ContDiffAt ℝ ∞ (fun y => Matrix.of (f y)) x := by
  let L : (Index → Index → ℂ) ≃L[ℝ] CTensor :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact L.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i))

theorem smooth_matrix_det {f : X → CTensor} {x : X}
    (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => (f y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => smooth_matrix_entry h (σ i) i)

theorem smooth_matrix_inv {f : X → CTensor} {x : X}
    (h : ContDiffAt ℝ ∞ f x) (hd : (f x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => (f y)⁻¹) x := by
  have ha (i j : Index) : ContDiffAt ℝ ∞ (fun y => (f y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply smooth_matrix_det
    refine smooth_matrix_of (f := fun y a b => (f y).updateRow j (Pi.single i 1) a b) ?_
    intro a b
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiffAt_const
    · exact smooth_matrix_entry h a b
  have hadj : ContDiffAt ℝ ∞ (fun y => (f y).adjugate) x := smooth_matrix_of ha
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (smooth_matrix_det h).inv hd |>.smul hadj

theorem det_eta : eta.det = -1 := by
  norm_num [eta, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem smooth_volume_factor {f : X → CTensor} {x : X}
    (h : ContDiffAt ℝ ∞ f x) (hd : (f x).det = -1) :
    ContDiffAt ℝ ∞ (fun y => (-(f y).det) ^ (1 / 2 : ℂ)) x := by
  have ha : AnalyticAt ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) (-(f x).det) :=
    analyticAt_id.cpow analyticAt_const (by rw [hd, neg_neg]; exact Complex.one_mem_slitPlane)
  exact ha.restrictScalars.contDiffAt.comp x (smooth_matrix_det h).neg

/-- The spacetime directional derivative of a jointly smooth family is jointly smooth. -/
theorem smooth_complexD {f : X → Four → ℂ} {x : X} {t : Four}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, t)) (i : Index) :
    ContDiffAt ℝ ∞ (Function.uncurry fun y => complexD (f y) i) (x, t) := by
  have hfamily : ContDiffAt ℝ (∞ + 1)
      (Function.uncurry fun (z : X × Four) u => f z.1 u) ((x, t), t) :=
    (show ContDiffAt ℝ (∞ + 1) (Function.uncurry f) (x, t) by simpa using h).comp
      ((x, t), t) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact (hfamily.fderiv_succ contDiffAt_snd).clm_apply contDiffAt_const

private theorem smooth_at_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → Four → V} {x : X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry f) (x, 0)) :
    ContDiffAt ℝ ∞ (fun y => f y 0) x :=
  h.comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem smooth_tensorMetric (c : Constants) {v : X → PlaneField} {x : X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry v) (x, 0)) :
    ContDiffAt ℝ ∞ (Function.uncurry fun y => tensorMetric c (v y)) (x, 0) :=
  contDiffAt_const.add (h.fst.const_smul c.vertex)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem det_tensorMetric_at_zero (c : Constants) {v : X → PlaneField} {x : X}
    (hz : v x 0 = 0) : (tensorMetric c (v x) 0).det = -1 := by
  simpa [tensorMetric, hz] using det_eta

theorem smooth_christoffel {g : X → Four → CTensor} {x : X}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (x, 0))
    (hi : ContDiffAt ℝ ∞ (Function.uncurry fun y p => (g y p)⁻¹) (x, 0))
    (a i j : Index) :
    ContDiffAt ℝ ∞ (Function.uncurry fun y p => christoffel (g y) p a i j) (x, 0) := by
  have hd (b k l : Index) :
      ContDiffAt ℝ ∞
        (Function.uncurry fun y => complexD (fun p => g y p b k) l) (x, 0) :=
    smooth_complexD (smooth_matrix_entry hg b k) l
  change ContDiffAt ℝ ∞ (fun z : X × Four => christoffel (g z.1) z.2 a i j) (x, 0)
  unfold christoffel
  refine (ContDiffAt.sum fun b _ => ?_).div_const 2
  exact (smooth_matrix_entry hi a b).mul (((hd b j i).add (hd b i j)).sub (hd i j b))

theorem smooth_ric {g : X → Four → CTensor} {x : X}
    (hΓ : ∀ a i j, ContDiffAt ℝ ∞
      (Function.uncurry fun y p => christoffel (g y) p a i j) (x, 0)) :
    ContDiffAt ℝ ∞ (fun y => ric (g y) 0) x := by
  unfold ric
  refine smooth_matrix_of fun i j => ContDiffAt.sum fun a _ => ?_
  have h₁ := smooth_at_zero (smooth_complexD (hΓ a j i) a)
  have h₂ := smooth_at_zero (smooth_complexD (hΓ a a i) j)
  exact (h₁.sub h₂).add (ContDiffAt.sum fun b _ =>
    ((smooth_at_zero (hΓ a a b)).mul (smooth_at_zero (hΓ b j i))).sub
      ((smooth_at_zero (hΓ a j b)).mul (smooth_at_zero (hΓ b a i))))

theorem smooth_gradProduct {v : X → PlaneField} {x : X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry v) (x, 0)) :
    ContDiffAt ℝ ∞ (fun y => gradProduct (v y) 0) x := by
  unfold gradProduct
  have hd (i : Index) :=
    smooth_at_zero (smooth_complexD (f := fun y p => (v y p).2) h.snd i)
  exact smooth_matrix_of fun i j => (hd i).mul (hd j)

theorem smooth_traceWith_family {g T : X → CTensor} {x : X}
    (hg : ContDiffAt ℝ ∞ g x) (hT : ContDiffAt ℝ ∞ T x) :
    ContDiffAt ℝ ∞ (fun y => traceWith (g y) (T y)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (smooth_matrix_entry hg i j).mul (smooth_matrix_entry hT i j)

/-- A smooth family through the zero field has a smooth Euler gradient. -/
theorem smooth_euler (c : Constants) (v : X → PlaneField) (x : X)
    (h : ContDiffAt ℝ ∞ (Function.uncurry v) (x, 0)) (hz : v x 0 = 0) :
    ContDiffAt ℝ ∞ (fun y => euler c (v y)) x := by
  have hg := smooth_tensorMetric c h
  have hd := det_tensorMetric_at_zero c hz
  have hi := smooth_matrix_inv hg (show (tensorMetric c (v x) 0).det ≠ 0 by rw [hd]; norm_num)
  have hg₀ := smooth_at_zero hg
  have hi₀ := smooth_at_zero (f := fun y p => (tensorMetric c (v y) p)⁻¹) hi
  have hΓ := smooth_christoffel hg hi
  have hR := smooth_ric hΓ
  have hT := smooth_gradProduct h
  have hJ := (hR.sub (((smooth_traceWith_family hi₀ hR).div_const 2).smul hg₀)).const_smul
      (-2 / (c.vertex : ℂ) ^ 2) |>.add
    ((hT.sub (((smooth_traceWith_family hi₀ hT).div_const 2).smul hg₀)).const_smul (1 / 2 : ℂ))
  have hφ (i : Index) := smooth_complexD (f := fun y p => (v y p).2) h.snd i
  have hs : ContDiffAt ℝ ∞ (fun y => ∑ i, ∑ j, (tensorMetric c (v y) 0)⁻¹ i j *
      (complexD (complexD (fun p => (v y p).2) j) i 0 -
      ∑ a, christoffel (tensorMetric c (v y)) 0 a i j *
        complexD (fun p => (v y p).2) a 0)) x := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (smooth_matrix_entry hi₀ i j).mul
        ((smooth_at_zero (smooth_complexD (hφ j) i)).sub ?_)
    exact ContDiffAt.sum fun a _ => (smooth_at_zero (hΓ a i j)).mul (smooth_at_zero (hφ a))
  exact (smooth_volume_factor hg₀ hd).smul
    ((((hi₀.mul hJ).mul hi₀).const_smul c.vertex).prodMk hs)

/-- A smooth family through the zero field has a smooth Lagrangian. -/
theorem smooth_lagrangian (c : Constants) (v : X → PlaneField) (x : X)
    (h : ContDiffAt ℝ ∞ (Function.uncurry v) (x, 0)) (hz : v x 0 = 0) :
    ContDiffAt ℝ ∞ (fun y => lagrangian c (v y)) x := by
  have hg := smooth_tensorMetric c h
  have hd := det_tensorMetric_at_zero c hz
  have hi := smooth_matrix_inv hg (show (tensorMetric c (v x) 0).det ≠ 0 by rw [hd]; norm_num)
  have hi₀ := smooth_at_zero (f := fun y p => (tensorMetric c (v y) p)⁻¹) hi
  have hR := smooth_ric (smooth_christoffel hg hi)
  have hT := smooth_gradProduct h
  exact (smooth_volume_factor (smooth_at_zero hg) hd).mul
    (smooth_traceWith_family hi₀
      ((hR.const_smul (2 / (c.vertex : ℂ) ^ 2)).sub (hT.const_smul (1 / 2 : ℂ))))

end QG.Scalar.Scattering
