import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Haar averaging on the scalar shell and on the residual coordinates. -/

noncomputable section

set_option maxHeartbeats 350000

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Scalar.Binding
open BindingInternalRotation (spatial)
open private RowRotation.bandSum_rotation RowRotation.frequency_rotation from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private spatial_continuous spatial_mul from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

namespace HousingHaar

def shell {n : ℕ} (g : VacancySO3) (k : Shell n) : Shell n :=
  vacancyShellIsometry (spatial g) n k

@[simp] theorem shell_apply {n : ℕ} (g : VacancySO3) (k : Shell n) (i : Fin n) :
    shell g k i = spatial g (k i) :=
  vacancyShellIsometry_apply _ _ _

theorem shell_continuous (n : ℕ) : Continuous (fun z : VacancySO3 × Shell n => shell z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [shell_apply]
  have h : Continuous (fun z : VacancySO3 × Shell n => (z.1, z.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have hh := spatial_continuous.comp h
  simpa only [Function.comp_def] using hh

theorem shell_mul {n : ℕ} (g h : VacancySO3) (k : Shell n) :
    shell (g * h) k = shell g (shell h k) := by
  funext i
  simp only [shell_apply, spatial_mul, LinearIsometryEquiv.trans_apply]

@[simp] theorem shell_norm {n : ℕ} (g : VacancySO3) (k : Shell n) : ‖shell g k‖ = ‖k‖ :=
  (vacancyShellIsometry (spatial g) n).norm_map k

theorem shell_preserving {n : ℕ} (g : VacancySO3) :
    MeasurePreserving (shell (n := n) g) volume volume :=
  vacancyShellIsometry_measurePreserving (spatial g) n

@[simp] theorem frequency_shell {c : Constants} {n : ℕ} (g : VacancySO3) (k : Shell n) (i : Fin n) :
    frequency c (shell g k i) = frequency c (k i) := by
  simp only [shell_apply, frequency, LinearIsometryEquiv.norm_map]

theorem total_norm {c : Constants} {n : ℕ} (g : VacancySO3) (q : Space3) (k : Shell n) :
    ‖spatial g q + c.length • ∑ i, shell g k i‖ = ‖q + c.length • ∑ i, k i‖ := by
  simpa only [map_add, map_smul, map_sum, shell_apply] using
    (spatial g).norm_map (q + c.length • ∑ i, k i)

@[simp] theorem bandSum_shell {c : Constants} {n : ℕ} (g : VacancySO3) (k : Shell n) (I : Set ℝ) :
    Body.bandSum c (shell g k) I = Body.bandSum c k I := by
  exact RowRotation.bandSum_rotation c (spatial g) k I

@[simp] theorem price_shell {c : Constants} {b : Radius} {p : Body.Calibration b}
    {n : ℕ} (a : ℝ) (hard : Bool) (g : VacancySO3) (k : Shell n) :
    Body.price p c a hard (shell g k) = Body.price p c a hard k := by
  exact RowRotation.price_rotation p c (spatial g) a hard k

theorem row_shell {c : Constants} {b : Radius} {p : Body.Calibration b} {n : ℕ}
    (a : ℝ) (copy hard : Bool) (g : VacancySO3) (q : Space3) (k : Shell n) (σ : Spins n) :
    Body.row p c a copy hard (spatial g q) (shell g k) σ ↔ Body.row p c a copy hard q k σ := by
  exact RowRotation.row_rotation p c (spatial g) a copy hard q k σ

theorem pull_continuous (n : ℕ) : Continuous (fun z : VacancySO3 × Shell n => shell z.1⁻¹ z.2) := by
  have hi : Continuous (fun z : VacancySO3 × Shell n => (z.1⁻¹, z.2)) :=
    continuous_inv.comp continuous_fst |>.prodMk continuous_snd
  have hh := (shell_continuous n).comp hi
  simpa only [Function.comp_def] using hh

def average {n : ℕ} (f : Shell n → ℝ) (k : Shell n) : ℝ :=
  ∫ g, f (shell g⁻¹ k) ∂vacancySO3Haar

theorem average_rotate {n : ℕ} (f : Shell n → ℝ) (g : VacancySO3) (k : Shell n) :
    average f (shell g k) = average f k := by
  simpa only [average, ← shell_mul, mul_inv_rev, inv_inv] using
    (integral_mul_left_eq_self (μ := vacancySO3Haar) (fun h => f (shell h⁻¹ k)) g⁻¹)

theorem average_measurable {n : ℕ} {f : Shell n → ℝ} (hf : Measurable f) :
    Measurable (average f) := by
  exact (hf.comp ((pull_continuous n).comp continuous_swap).measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem average_zero {n : ℕ} {f : Shell n → ℝ} {k : Shell n}
    (hk : ∀ g, f (shell g⁻¹ k) = 0) : average f k = 0 := by
  simp only [average, hk, integral_zero]

theorem orbit_integrable {n : ℕ} {f : Shell n → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ k, ‖f k‖ ≤ C) (k : Shell n) :
    Integrable (fun g => f (shell g⁻¹ k)) vacancySO3Haar := by
  apply (integrable_const C).mono' _ (ae_of_all _ fun g => hC (shell g⁻¹ k))
  exact (hf.comp ((pull_continuous n).comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable

theorem average_bounds {n : ℕ} {f : Shell n → ℝ} (hf : Measurable f) {C : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hC : ∀ k, f k ≤ C) (k : Shell n) :
    average f k ∈ Icc 0 C := by
  have hI := orbit_integrable hf (fun k => (Real.norm_of_nonneg (h0 k)).symm ▸ hC k) k
  refine ⟨integral_nonneg fun g => h0 (shell g⁻¹ k), ?_⟩
  simpa only [average, integral_const, probReal_univ, one_smul] using
    (integral_mono hI (integrable_const (μ := vacancySO3Haar) C) fun g => hC (shell g⁻¹ k))

theorem average_mass {n : ℕ} {f : Shell n → ℝ} (hf : Measurable f) {C : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hC : ∀ k, f k ≤ C) :
    ∫⁻ k, ENNReal.ofReal (average f k) ∂(volume : Measure (Shell n)) =
      ∫⁻ k, ENNReal.ofReal (f k) ∂(volume : Measure (Shell n)) := by
  have hJ : Measurable (fun z : Shell n × VacancySO3 => ENNReal.ofReal (f (shell z.2⁻¹ z.1))) :=
    (hf.comp ((pull_continuous n).comp continuous_swap).measurable).ennreal_ofReal
  simp_rw [average, ofReal_integral_eq_lintegral_ofReal
    (orbit_integrable hf (fun k => (Real.norm_of_nonneg (h0 k)).symm ▸ hC k) _)
    (ae_of_all _ fun g => h0 (shell g⁻¹ _))]
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  simp_rw [(shell_preserving _).lintegral_comp (hf.ennreal_ofReal)]
  simp

theorem average_memLp {n : ℕ} {f : Shell n → ℝ} (hf : Measurable f) {C : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hC : ∀ k, f k ≤ C)
    (hL : MemLp (fun k => (f k : ℂ)) 2 volume) :
    MemLp (fun k => (average f k : ℂ)) 2 volume := by
  have hs (k : Shell n) : f k ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (h0 k) (hC k) 2
  have hI (k : Shell n) := orbit_integrable hf
    (fun l => (Real.norm_of_nonneg (h0 l)).symm ▸ hC l) k
  have hIs (k : Shell n) := orbit_integrable (hf.pow_const 2)
    (fun l => (Real.norm_of_nonneg (sq_nonneg (f l))).symm ▸ hs l) k
  have hJ (k : Shell n) : average f k ^ 2 ≤ average (fun l => f l ^ 2) k :=
    (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
      (continuous_id.pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun g => h0 (shell g⁻¹ k)) (hI k) (hIs k)
  have hnonneg (k : Shell n) : 0 ≤ average f k := (average_bounds hf h0 hC k).1
  have hfNorm {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg hr, ENNReal.ofReal_pow hr]
  have ha : AEStronglyMeasurable (fun k => (average f k : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (average_measurable hf)).aestronglyMeasurable
  have hp₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hpTop ha).2
  have hLf := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hpTop hL.aestronglyMeasurable).1 hL
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [h2, hfNorm (hnonneg _)]
  simp_rw [h2, hfNorm (h0 _)] at hLf
  apply lt_of_le_of_lt (lintegral_mono fun k => ENNReal.ofReal_le_ofReal (hJ k))
  rwa [average_mass (hf.pow_const 2) (fun k => sq_nonneg (f k)) hs]

end HousingHaar

end QG.Scalar.Records
