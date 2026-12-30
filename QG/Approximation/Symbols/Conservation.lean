import QG.Approximation.Symbols.Modulation

/-! Integrate out the zeroth momentum. The remaining d momenta have product Lebesgue measure, with no change to a surface measure. -/

noncomputable section
open MeasureTheory Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {d : ℕ}

abbrev Momenta (d : ℕ) := Fin d → Space3

def polygon (k : Momenta d) : Momenta (d+1) := Fin.cons (-(∑ i, k i)) k

@[simp] theorem polygon_zero (k : Momenta d) : polygon k 0 = -(∑ i, k i) := rfl

@[simp] theorem polygon_succ (k : Momenta d) (i : Fin d) : polygon k i.succ = k i :=
  Fin.cons_succ ..

theorem sum_polygon (k : Momenta d) : ∑ i, polygon k i = 0 := by
  simp [Fin.sum_univ_succ]

theorem polygon_continuous : Continuous (polygon (d := d)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [polygon_zero]; fun_prop
  | succ i => simp only [polygon_succ]; fun_prop

theorem polygon_smul (r : ℝ) (k : Momenta d) : polygon (r • k) = r • polygon k := by
  funext i
  cases i using Fin.cases with
  | zero => simp [smul_sum]
  | succ i => simp

def fourierTrace (f : Fin (d+1) → Test) (k : Momenta d) : ℂ :=
  ∏ i, analyze (f i) (polygon k i)

def inverseKernel (f : Fin (d+1) → Test) (k : Momenta d) (x : Space3) : ℂ :=
  oscillation (∑ i, k i) x * (f 0 x : ℂ) * ∏ i, analyze (f i.succ) (k i)

theorem kernel_integrable (f : Fin (d+1) → Test) :
    Integrable (Function.uncurry (inverseKernel f)) := by
  have hi := Integrable.fintype_prod (ι := Fin d) (E := Space3) (𝕜 := ℝ)
    (μ := fun _ => volume) (f := fun i x => ‖analyze (f i.succ) x‖)
    (fun i => ((analyze (f i.succ)).integrable (μ := volume)).norm)
  have hi' : Integrable (fun k : Momenta d => ∏ i, ‖analyze (f i.succ) (k i)‖) := hi
  have hc : Continuous (Function.uncurry (inverseKernel f)) := by
    unfold inverseKernel Function.uncurry oscillation
    fun_prop
  apply (hi'.mul_prod ((f 0).integrable (μ := volume)).norm).mono' hc.aestronglyMeasurable
  filter_upwards with z
  simp only [Function.uncurry,inverseKernel,norm_mul,oscillation_norm,one_mul,norm_prod,
    Complex.norm_real,mul_comm]
  exact le_rfl

theorem kernel_at (f : Fin (d+1) → Test) (k : Momenta d) :
    (∫ x, inverseKernel f k x) = fourierTrace f k := by
  rw [fourierTrace,Fin.prod_univ_succ,polygon_zero]
  simp only [polygon_succ,inverseKernel,integral_mul_const,oscillation_integral]

theorem trace_integrable (f : Fin (d+1) → Test) : Integrable (fourierTrace f) := by
  simp_rw [show fourierTrace f = _ from (funext (kernel_at f)).symm]
  exact (kernel_integrable f).integral_prod_left

theorem kernel_inverse (f : Fin (d+1) → Test) (x : Space3) :
    (∫ k, inverseKernel f k x) = (angularVolume:ℂ)^d * ↑(∏ i, f i x) := by
  have he (k : Momenta d) :
      inverseKernel f k x = (f 0 x:ℂ) *
        ∏ i, oscillation (k i) x * analyze (f i.succ) (k i) := by
    rw [inverseKernel,oscillation_sum,prod_mul_distrib,mul_comm _ (f 0 x : ℂ),mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => Space3)
    (fun i y => oscillation y x * analyze (f i.succ) y)]
  simp only [analyze_inversion,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Complex.ofReal_prod,Fin.prod_univ_succ,mul_left_comm]

theorem conservation_plane (f : Fin (d+1) → Test) :
    (∫ k, fourierTrace f k) = (angularVolume : ℂ)^d * ↑(∫ x, ∏ i, f i x) := by
  have h := integral_integral_swap (f := inverseKernel f) (kernel_integrable f)
  simp_rw [kernel_at,kernel_inverse] at h
  rwa [integral_const_mul,integral_complex_ofReal] at h

end QG.Approximation
