import QG.ScalarModel.WickField
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Boson
open ScalarModel

section AnalyticMatrix

variable {𝕜 D : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
variable {h g : D → Matrix Axis Axis ℂ} {x : D}

theorem analytic_matrix_det (hh : ∀ i j, AnalyticAt 𝕜 (fun y => h y i j) x) :
    AnalyticAt 𝕜 (fun y => (h y).det) x := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hh _ i)

theorem analytic_matrix_inv (hh : ∀ i j, AnalyticAt 𝕜 (fun y => h y i j) x)
    (hdet : (h x).det ≠ 0) (i j : Axis) :
    AnalyticAt 𝕜 (fun y => (h y)⁻¹ i j) x := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((analytic_matrix_det hh).inv hdet).mul
  apply analytic_matrix_det
  intro b d
  by_cases hb : b = j
  · simp [Matrix.updateRow_apply, hb, analyticAt_const]
  · simp [Matrix.updateRow_apply, hb, hh b d]

theorem analytic_matrix_mul (hh : ∀ i j, AnalyticAt 𝕜 (fun y => h y i j) x)
    (hg : ∀ i j, AnalyticAt 𝕜 (fun y => g y i j) x) (i j : Axis) :
    AnalyticAt 𝕜 (fun y => (h y * g y) i j) x := by
  simp_rw [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun b _ => (hh _ _).mul (hg _ _)

end AnalyticMatrix

section Derivative

variable {f g : Space3 → ℂ} {x : Space3}

theorem cd_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (d : Axis) :
    cd (fun y => f y + g y) d x = cd f d x + cd g d x := by
  simp [cd, fderiv_fun_add hf hg]

theorem cd_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (d : Axis) :
    cd (fun y => f y - g y) d x = cd f d x - cd g d x := by
  simp [cd, fderiv_fun_sub hf hg]

theorem cd_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (d : Axis) :
    cd (fun y => f y * g y) d x = cd f d x * g x + f x * cd g d x := by
  simp [cd, fderiv_fun_mul hf hg, add_comm, mul_comm]

theorem cd_const (c : ℂ) (d : Axis) (x : Space3) : cd (fun _ => c) d x = 0 := by
  simp [cd]

theorem cd_const_mul (c : ℂ) (hf : DifferentiableAt ℝ f x) (d : Axis) :
    cd (fun y => c * f y) d x = c * cd f d x := by
  rw [cd_mul (differentiableAt_const c) hf, cd_const, zero_mul, zero_add]

theorem cd_mul_const (hf : DifferentiableAt ℝ f x) (c : ℂ) (d : Axis) :
    cd (fun y => f y * c) d x = cd f d x * c := by
  rw [cd_mul hf (differentiableAt_const c), cd_const, mul_zero, add_zero]

theorem cd_div_const (hf : DifferentiableAt ℝ f x) (c : ℂ) (d : Axis) :
    cd (fun y => f y / c) d x = cd f d x / c := by
  simp only [div_eq_mul_inv]
  exact cd_mul_const hf _ d

theorem cd_sum {ι : Type*} (s : Finset ι) (f : ι → Space3 → ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (d : Axis) :
    cd (fun y => ∑ i ∈ s, f i y) d x = ∑ i ∈ s, cd (f i) d x := by
  simp only [cd, fderiv_fun_sum hf, sum_apply]

theorem cd_eventuallyEq (d : Axis) {f g : Space3 → ℂ} (hfg : f =ᶠ[𝓝 x] g) :
    cd f d x = cd g d x := by
  rw [cd, cd, hfg.fderiv_eq]

def cdMatrix (h : CMetric) (d : Axis) (x : Space3) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => cd (fun y => h y i j) d x

theorem cd_matrix_mul {h g : CMetric}
    (hh : ∀ i j, DifferentiableAt ℝ (fun y => h y i j) x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (d : Axis) :
    cdMatrix (fun y => h y * g y) d x = cdMatrix h d x * g x + h x * cdMatrix g d x := by
  ext i j
  simp only [cdMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [cd_sum _ (fun b y => h y i b * g y b j) (fun b _ => (hh i b).mul (hg b j))]
  simp only [cd_mul (hh _ _) (hg _ _), Finset.sum_add_distrib]

theorem cd_matrix_inv {h : CMetric}
    (hh : ∀ i j, AnalyticAt ℝ (fun y => h y i j) x)
    (hdet : (h x).det ≠ 0) (d : Axis) :
    cdMatrix (fun y => (h y)⁻¹) d x = -(h x)⁻¹ * cdMatrix h d x * (h x)⁻¹ := by
  have hdetev : ∀ᶠ y in 𝓝 x, (h y).det ≠ 0 :=
    (analytic_matrix_det hh).continuousAt.eventually_ne hdet
  have hidentity : cdMatrix (fun y => (h y)⁻¹ * h y) d x = 0 := by
    ext i j
    simp only [cdMatrix, Matrix.of_apply, Matrix.zero_apply]
    exact (cd_eventuallyEq d (f := fun y => ((h y)⁻¹ * h y) i j)
      (g := fun _ => (1 : Matrix Axis Axis ℂ) i j)
      (hdetev.mono fun y hy => congrArg (fun A : Matrix Axis Axis ℂ => A i j)
        (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)))).trans (cd_const _ _ _)
  have hprod := cd_matrix_mul
    (fun i j => (analytic_matrix_inv hh hdet i j).differentiableAt)
    (fun i j => (hh i j).differentiableAt) d
  rw [hidentity] at hprod
  have hcancel : cdMatrix (fun y => (h y)⁻¹) d x * h x = -((h x)⁻¹ * cdMatrix h d x) :=
    eq_neg_of_add_eq_zero_left hprod.symm
  calc
    _ = (cdMatrix (fun y => (h y)⁻¹) d x * h x) * (h x)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]
    _ = _ := by simp only [hcancel, Matrix.neg_mul]

end Derivative
end QG.Boson
