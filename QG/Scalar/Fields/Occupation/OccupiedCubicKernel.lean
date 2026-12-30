import QG.Scalar.Fields.Occupation.OccupiedCubicTransfer
import QG.Boson.WhiteSymbol

/-! Centering, screening and square integrability of the occupied cubic kernel. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal TensorTests

def cubicCenter (k : Shell 3) : Shell 3 :=
  fun i => k i - (1 / 3 : ℝ) • ∑ j, k j

theorem cubicCenter_sum (k : Shell 3) : (∑ i, cubicCenter k i) = 0 := by
  simp only [cubicCenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem cubicCenter_measurable : Measurable cubicCenter := by
  refine Measurable.of_eval fun i => (measurable_pi_apply i).sub ?_
  have h : Measurable (fun k : Shell 3 => ∑ j, k j) :=
    Finset.univ.measurable_sum fun j _ => measurable_pi_apply j
  exact (measurable_const (a := (1 / 3 : ℝ))).smul h

private theorem measurable_cubicSpins {X : Type*} [MeasurableSpace X]
    {f : X → Spins 3 → ℂ} (hf : ∀ a, Measurable fun k => f k a) :
    Measurable (fun p : X × Spins 3 => f p.1 p.2) := by
  refine measurable_from_prod_countable_left fun a => ?_
  exact hf a

/-- Reproject a plane coefficient to all three output screens. -/
def cubicExtended (C : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  ∑ b : Spins 3, C (cubicCenter k) b * ∏ j, screenCoordinate (b j) (k j) (a j)

theorem cubicExtended_measurable {C : Shell 3 → Spins 3 → ℂ}
    (hC : ∀ a, Measurable fun k => C k a) (a : Spins 3) :
    Measurable (fun k => cubicExtended C k a) := by
  exact Finset.univ.measurable_sum fun b _ =>
    ((hC b).comp cubicCenter_measurable).mul (Finset.measurable_fun_prod _ fun j _ =>
      (measurable_screenCoordinate (b j) (a j)).comp (measurable_pi_apply j))

theorem cubicExtended_norm {C : Shell 3 → Spins 3 → ℂ} {M : ℝ}
    (hC : ∀ k a, (∑ j, k j) = 0 → ‖C k a‖ ≤ M) (k : Shell 3) (a : Spins 3) :
    ‖cubicExtended C k a‖ ≤ (Fintype.card (Spins 3) : ℝ) * M := by
  unfold cubicExtended
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Spins 3, M := Finset.sum_le_sum fun b _ => by
      rw [norm_mul, norm_prod]
      apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC _ _ (cubicCenter_sum k))
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ =>
        cubicScreenCoordinate_norm_le (b j) (a j) (k j)
    _ = _ := by simp

/-- The defect bump multiplies the centered and reprojected coefficient.
The gate is the annular extension cutoff in the three output momenta. -/
def cubicRegularized (σ : ℝ) (C : Shell 3 → Spins 3 → ℂ) (d : Space3 → ℂ)
    (gate : Shell 3 → ℂ) (p : Modes 3) : ℂ :=
  (σ : ℂ) * d (cubicDefect p) * gate p.1 * cubicExtended C p.1 p.2

theorem cubicRegularized_memLp {σ R M B : ℝ} {C : Shell 3 → Spins 3 → ℂ}
    (hCm : ∀ a, Measurable fun k => C k a)
    (hC : ∀ k a, (∑ j, k j) = 0 → ‖C k a‖ ≤ M)
    {d : Space3 → ℂ} (hdm : Measurable d) (hd : ∀ x, ‖d x‖ ≤ B)
    {gate : Shell 3 → ℂ} (hgm : Measurable gate) (hg : ∀ k, ‖gate k‖ ≤ 1)
    (hsupport : ∀ k ∉ Metric.closedBall (0 : Shell 3) R, gate k = 0) :
    MemLp (cubicRegularized σ C d gate) 2 (dm 3) := by
  let S : Set (Modes 3) := Metric.closedBall (0 : Shell 3) R ×ˢ univ
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ
  have hμ : dm 3 S < ⊤ := by
    unfold dm S
    rw [Measure.prod_prod]
    apply ENNReal.mul_lt_top measure_closedBall_lt_top
    simp [Measure.count_apply_finite _ (Set.toFinite _)]
  have hmeas : Measurable (cubicRegularized σ C d gate) := by
    have hD : Measurable (cubicDefect : Modes 3 → Space3) :=
      Finset.univ.measurable_sum fun j _ => (measurable_pi_apply j).comp measurable_fst
    exact ((measurable_const.mul (hdm.comp hD)).mul (hgm.comp measurable_fst)).mul
      (measurable_cubicSpins (cubicExtended_measurable hCm))
  have hbound (p : Modes 3) :
      ‖cubicRegularized σ C d gate p‖ ≤ |σ| * B * ((Fintype.card (Spins 3) : ℝ) * M) := by
    rw [cubicRegularized, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hB := (norm_nonneg _).trans (hd (0 : Space3))
    apply mul_le_mul _ (cubicExtended_norm hC p.1 p.2) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (hg p.1)).trans
      (mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
  have he : S.indicator (cubicRegularized σ C d gate) = cubicRegularized σ C d gate := by
    funext p
    by_cases hp : p ∈ S
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp, cubicRegularized, hsupport _ (by simpa [S] using hp), mul_zero, zero_mul]
  rw [← he, memLp_indicator_iff_restrict hS.nullMeasurableSet]
  let : IsFiniteMeasure ((dm 3).restrict S) := ⟨by simpa using hμ⟩
  exact MemLp.of_bound hmeas.aestronglyMeasurable _ (Eventually.of_forall hbound)

def anchorDefectRadius (σ : ℝ) : ℝ := σ ^ (21 / 20 : ℝ)
def anchorLegRadius (σ : ℝ) : ℝ := σ ^ (4 / 5 : ℝ)
def anchorOccupationScale (σ : ℝ) : ℝ := σ ^ (-(2 : ℝ) + 1 / 16)

def cubicScaledDefectBump (δ : ℝ) (D : Space3 → ℂ) (k : Space3) : ℂ :=
  ((δ ^ 3)⁻¹ : ℝ) * D (δ⁻¹ • k)

theorem cubicScaledDefectBump_measurable {D : Space3 → ℂ} (hD : Measurable D) (δ : ℝ) :
    Measurable (cubicScaledDefectBump δ D) := by
  have h : Continuous (fun k : Space3 => δ⁻¹ • k) := continuous_id.const_smul (δ⁻¹ : ℝ)
  exact measurable_const.mul (hD.comp h.measurable)

theorem cubicScaledDefectBump_norm {D : Space3 → ℂ} {B : ℝ} (hD : ∀ k, ‖D k‖ ≤ B)
    (δ : ℝ) (k : Space3) : ‖cubicScaledDefectBump δ D k‖ ≤ |(δ ^ 3)⁻¹| * B := by
  rw [cubicScaledDefectBump, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)

end QG.Scalar.Fields.OccupiedSandwich
