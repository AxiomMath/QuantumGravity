import QG.Boson.Symbol.CubicJet
import QG.Boson.Symbol.Multilinear
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Matrix.Norms.Elementwise
namespace QG.Boson
open ScalarModel

def momentumRadius (k : Shell 3) : ℝ := ∑ j, ‖k j‖

theorem norm_le_momentumRadius (k : Shell 3) (j : Fin 3) :
    ‖k j‖ ≤ momentumRadius k :=
  Finset.single_le_sum (fun i _ => norm_nonneg (k i)) (Finset.mem_univ j)

theorem momentumRadius_pos {k : Shell 3} (hk : ∀ j, k j ≠ 0) :
    0 < momentumRadius k := (norm_pos_iff.mpr (hk 0)).trans_le (norm_le_momentumRadius k 0)

theorem measurable_momentumRadius : Measurable momentumRadius :=
  Finset.measurable_fun_sum _ fun j _ => continuous_norm.measurable.comp (measurable_pi_apply j)

def legWeight (k : Space3) : ℂ := -Complex.I / ‖k‖

private def phaseDirection (k : Space3) (d : Axis) : ℂ := Complex.I * k d

private def phaseLinear (k : Space3) : Space3 →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))

private theorem phaseLinear_apply (k x : Space3) :
    phaseLinear k x = Complex.I * ⟪k, x⟫_ℝ := rfl

private theorem phaseLinear_axis (k : Space3) (d : Axis) :
    phaseLinear k (axis d) = phaseDirection k d := by
  rw [phaseLinear_apply]
  simp [phaseDirection, axis, EuclideanSpace.inner_single_right]

private theorem waveEntry_analytic (k : Space3) (C : ℂ) (x : Space3) :
    AnalyticAt ℝ (fun y => Complex.exp (phaseLinear k y) * C) x := by
  have h : AnalyticAt ℝ Complex.exp (phaseLinear k x) :=
    (analyticAt_cexp (z := phaseLinear k x)).restrictScalars (𝕜 := ℝ)
  exact (h.comp ((phaseLinear k).analyticAt x)).mul analyticAt_const

private theorem waveEntry_cd (k : Space3) (C : ℂ) (d : Axis) (x : Space3) :
    cd (fun y => Complex.exp (phaseLinear k y) * C) d x =
      Complex.exp (phaseLinear k x) * (phaseDirection k d * C) := by
  have h := ((Complex.hasStrictFDerivAt_exp_real (phaseLinear k x)).hasFDerivAt.comp x
    (phaseLinear k).hasFDerivAt).mul_const C
  change (fderiv ℝ (fun y => (Complex.exp ∘ phaseLinear k) y * C) x) (axis d) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
    phaseLinear_axis]
  ring

def weightedWaves (s : Finset (Fin 3)) (w : Fin 3 → ℂ) (v : Amp) (k : Shell 3) : CMetric :=
  ∑ j ∈ s, w j • waveTensor v (k j)

private theorem weightedWaves_entry (s : Finset (Fin 3)) (w : Fin 3 → ℂ) (v : Amp)
    (k : Shell 3) (x : Space3) (i l : Axis) :
    weightedWaves s w v k x i l =
      ∑ j ∈ s, Complex.exp (phaseLinear (k j) x) * (w j * v (k j) (tt i l)) := by
  simp only [weightedWaves, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
    waveTensor, phaseLinear_apply, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem weightedWaves_analytic (s : Finset (Fin 3)) (w : Fin 3 → ℂ) (v : Amp)
    (k : Shell 3) (x : Space3) (i l : Axis) :
    AnalyticAt ℝ (fun y => weightedWaves s w v k y i l) x := by
  simp_rw [weightedWaves_entry]
  exact Finset.analyticAt_fun_sum _ fun j _ => waveEntry_analytic (k j) _ x

private theorem cd_weightedWaves (s : Finset (Fin 3)) (w : Fin 3 → ℂ) (v : Amp)
    (k : Shell 3) (x : Space3) (d i l : Axis) :
    cd (fun y => weightedWaves s w v k y i l) d x =
      weightedWaves s (fun j => phaseDirection (k j) d * w j) v k x i l := by
  simp_rw [weightedWaves_entry]
  rw [cd_sum _ (fun j y => Complex.exp (phaseLinear (k j) y) * (w j * v (k j) (tt i l)))
    (fun j _ => (waveEntry_analytic (k j) _ x).differentiableAt)]
  exact Finset.sum_congr rfl fun j _ => by rw [waveEntry_cd]; ring

theorem weightedWaves_cd_analytic (s : Finset (Fin 3)) (w : Fin 3 → ℂ) (v : Amp)
    (k : Shell 3) (x : Space3) (d i l : Axis) :
    AnalyticAt ℝ (fun y => cd (fun z => weightedWaves s w v k z i l) d y) x := by
  simp_rw [cd_weightedWaves]
  exact weightedWaves_analytic _ _ _ _ _ _ _

def tensorEntries (v : Fibre) : MetricMatrix := Matrix.of fun i j => v (tt i j)

private def legJet (r : ℝ) (k : Space3) (v : Fibre) : CubicJet :=
  (tensorEntries v, (fun d => (phaseDirection k d / r) • tensorEntries v),
    (fun e d => ((phaseDirection k e / r) * (phaseDirection k d / r)) • tensorEntries v),
    (Complex.I * (‖k‖ / r) : ℂ) • tensorEntries v)

def normalizedLeg (r : ℝ) (k : Space3) : Fibre →L[ℂ] CubicJet :=
  ({ toFun := legJet r k
     map_add' := by
       intro v w
       ext <;> simp [legJet, tensorEntries, mul_add]
     map_smul' := by
       intro c v
       ext <;> simp [legJet, tensorEntries] <;> ring } : Fibre →ₗ[ℂ] CubicJet).toContinuousLinearMap

theorem normalizedLeg_apply (r : ℝ) (k : Space3) (v : Fibre) :
    normalizedLeg r k v = legJet r k v := rfl

private theorem prod_fst_sum {A B J : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset J) (f : J → A × B) : (∑ j ∈ s, f j).1 = ∑ j ∈ s, (f j).1 :=
  map_sum (AddMonoidHom.fst A B) f s

private theorem prod_snd_sum {A B J : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset J) (f : J → A × B) : (∑ j ∈ s, f j).2 = ∑ j ∈ s, (f j).2 :=
  map_sum (AddMonoidHom.snd A B) f s

theorem normalizedCubicJet_waves (s : Finset (Fin 3)) (v : Amp) {k : Shell 3}
    (hk : ∀ j, k j ≠ 0) :
    normalizedCubicJet (momentumRadius k) (weightedWaves s (fun j => legWeight (k j)) v k)
        (weightedWaves s (fun _ => 1) v k) =
      ∑ j ∈ s, legWeight (k j) • normalizedLeg (momentumRadius k) (k j) (v (k j)) := by
  let r := momentumRadius k
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (momentumRadius_pos hk).ne'
  have hzero k' : phaseLinear k' 0 = 0 := map_zero _
  simp only [normalizedLeg_apply]
  apply Prod.ext
  · ext i l
    simp only [normalizedCubicJet, prod_fst_sum, weightedWaves_entry, hzero, Complex.exp_zero,
      one_mul, Prod.smul_fst, legJet, Matrix.sum_apply, Matrix.smul_apply, tensorEntries,
      Matrix.of_apply, smul_eq_mul]
  · apply Prod.ext
    · funext d
      ext i l
      simp only [normalizedCubicJet, Pi.smul_apply, Matrix.smul_apply, cdMatrix, Matrix.of_apply,
        prod_snd_sum, prod_fst_sum, Finset.sum_apply, Matrix.sum_apply, Prod.smul_fst, Prod.smul_snd,
        legJet, tensorEntries, smul_eq_mul]
      simp_rw [cd_weightedWaves, weightedWaves_entry, hzero, Complex.exp_zero, one_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [div_eq_mul_inv]; ring
    · apply Prod.ext
      · funext e d
        ext i l
        simp only [normalizedCubicJet, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply,
          prod_snd_sum, prod_fst_sum, Finset.sum_apply, Matrix.sum_apply, Prod.smul_fst, Prod.smul_snd,
          legJet, tensorEntries, smul_eq_mul]
        simp_rw [cd_weightedWaves, weightedWaves_entry, hzero, Complex.exp_zero, one_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [div_eq_mul_inv]; ring
      · ext i l
        simp only [normalizedCubicJet, Matrix.smul_apply, weightedWaves_entry, hzero,
          Complex.exp_zero, one_mul, prod_snd_sum, Matrix.sum_apply, Prod.smul_snd,
          legJet, tensorEntries, Matrix.of_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : (‖k j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hk j))
        simp only [legWeight]
        field_simp [hr, hj]
        rw [Complex.I_sq]
        ring

theorem legWeight_norm (k : Space3) : ‖legWeight k‖ = ‖k‖⁻¹ := by
  simp [legWeight]

theorem measurable_legWeight : Measurable legWeight :=
  measurable_const.div continuous_norm.measurable.complex_ofReal

theorem measurable_spatial_component (i : Axis) : Measurable (fun k : Space3 => k i) :=
  (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i).measurable

theorem measurable_normalizedLeg (j : Fin 3) (v : Fibre) :
    Measurable (fun k : Shell 3 => normalizedLeg (momentumRadius k) (k j) v) := by
  have h (d : Axis) : Measurable (fun k : Shell 3 => phaseDirection (k j) d / (momentumRadius k : ℂ)) :=
    (measurable_const.mul ((measurable_spatial_component d).comp
      (measurable_pi_apply j)).complex_ofReal).div measurable_momentumRadius.complex_ofReal
  have hp : Measurable (fun k : Shell 3 => Complex.I * ((‖k j‖ : ℂ) / (momentumRadius k : ℂ))) :=
    measurable_const.mul
      ((continuous_norm.measurable.comp (measurable_pi_apply j)).complex_ofReal.div
        measurable_momentumRadius.complex_ofReal)
  simp only [normalizedLeg_apply, legJet]
  exact measurable_const.prodMk ((Measurable.of_eval fun d => (h d).smul measurable_const).prodMk
    ((Measurable.of_eval fun e => Measurable.of_eval fun d => ((h e).mul (h d)).smul
      measurable_const).prodMk (hp.smul measurable_const)))

theorem norm_normalizedLeg_le {k : Shell 3} (hk : 0 < momentumRadius k) (j : Fin 3) (v : Fibre) :
    ‖normalizedLeg (momentumRadius k) (k j) v‖ ≤ ‖v‖ := by
  have hD (d : Axis) : ‖phaseDirection (k j) d / (momentumRadius k : ℂ)‖ ≤ 1 := by
    simp only [phaseDirection, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hk.le]
    exact (div_le_one hk).mpr ((PiLp.norm_apply_le (k j) d).trans (norm_le_momentumRadius k j))
  have hp : ‖Complex.I * ((‖k j‖ : ℂ) / (momentumRadius k : ℂ))‖ ≤ 1 := by
    simp only [norm_mul, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg (k j)), Real.norm_of_nonneg hk.le]
    exact (div_le_one hk).mpr (norm_le_momentumRadius k j)
  have hV : ‖tensorEntries v‖ ≤ ‖v‖ :=
    (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i l => norm_le_pi_norm v (tt i l)
  simp only [normalizedLeg_apply, legJet, Prod.norm_def, max_le_iff]
  refine ⟨hV, ?_, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro d
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hD d)).trans hV
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro e
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro d
    rw [norm_smul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hD e)).trans (hD d))).trans hV
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans hV

end QG.Boson
