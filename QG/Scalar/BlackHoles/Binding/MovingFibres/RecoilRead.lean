import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding
import QG.Scalar.BlackHoles.Binding.MovingFibres.RecoilSFinite

/-! Isometric insertion of shape and filling coefficients into the physical
recoil law using the exact Jacobian. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.Canonical.ReserveFibre
open QG.Canonical.BindingRanges (shape)
open scoped ENNReal

namespace QG.Scalar.Binding.HardFibreProduct

open private memLp_two_iff from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {c : Constants} {n : ℕ} [NeZero n]
  (H : HardFibreDensity.Patch c n) (d : ℝ) (P : Space3)

abbrev Coefficient := Shell (n + 1) × Occupation

def shapeCoordinate (v : Coefficient (n := n)) : Coefficient (n := n) :=
  (shape v.1, v.2)

omit [NeZero n] in
theorem shapeCoordinate_measurable : Measurable (shapeCoordinate (n := n)) :=
  ((vacancyShape_measurable _).comp measurable_fst).prodMk measurable_snd

abbrev shapeFillingMeasure : Measure (Coefficient (n := n)) :=
  H.reference.prod (occupationMeasure.restrict (recoilCut c d P))

private def density (v : Coefficient (n := n)) : ℝ≥0∞ :=
  ENNReal.ofReal (H.halfDensity v.1 ^ 2)

omit [NeZero n] in
private theorem measurable_density : Measurable (density H) :=
  ((H.halfDensity_measurable.comp measurable_fst).pow_const 2).ennreal_ofReal

/-- The physical weighted shape-coordinate pushforward is exactly the
normalized shape measure times the recoil-restricted filling measure. -/
theorem map_shapeCoordinate :
    Measure.map shapeCoordinate ((H.hardMeasure.recoiling d P).withDensity (density H)) =
      shapeFillingMeasure H d P := by
  let : SFinite occupationMeasure := by unfold occupationMeasure; infer_instance
  let : IsFiniteMeasure H.reference := ⟨by rw [H.reference_normalized]; norm_num⟩
  apply Measure.ext
  intro A hA
  let F : Coefficient (n := n) → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ v, F v ∂Measure.map shapeCoordinate
    ((H.hardMeasure.recoiling d P).withDensity (density H))) =
    ∫⁻ v, F v ∂shapeFillingMeasure H d P
  have hcomp : Measurable (fun v => F (shapeCoordinate v)) :=
    hF.comp shapeCoordinate_measurable
  rw [lintegral_map hF shapeCoordinate_measurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density H) hcomp,
    lintegral_prod_symm _ hF.aemeasurable]
  exact recoiling_lintegral H d P hF

private def weighted (g : Coefficient (n := n) → ℂ) (v : Coefficient (n := n)) : ℂ :=
  (H.halfDensity v.1 : ℂ) * g (shapeCoordinate v)

omit [NeZero n] in
private theorem weighted_measurable {g : Coefficient (n := n) → ℂ} (hg : Measurable g) :
    Measurable (weighted H g) :=
  (Complex.continuous_ofReal.measurable.comp (H.halfDensity_measurable.comp measurable_fst)).mul
    (hg.comp shapeCoordinate_measurable)

private theorem weighted_ae {g f : Coefficient (n := n) → ℂ}
    (h : g =ᵐ[shapeFillingMeasure H d P] f) :
    weighted H g =ᵐ[H.hardMeasure.recoiling d P] weighted H f := by
  have he : ∀ᵐ v ∂((H.hardMeasure.recoiling d P).withDensity (density H)),
      g (shapeCoordinate v) = f (shapeCoordinate v) :=
    ae_of_ae_map shapeCoordinate_measurable.aemeasurable (map_shapeCoordinate H d P ▸ h)
  filter_upwards [(ae_withDensity_iff (measurable_density H)).mp he] with v hv
  by_cases hd : H.halfDensity v.1 = 0
  · simp [weighted, hd]
  · have hd' : density H v ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hd))
    simp only [weighted, hv hd']

private theorem weighted_square (g : Lp ℂ 2 (shapeFillingMeasure H d P)) :
    (∫⁻ v, ‖weighted H g v‖ₑ ^ (2 : ℕ) ∂H.hardMeasure.recoiling d P) =
      ‖g‖ₑ ^ (2 : ℕ) := by
  have hg : Measurable (fun z => ‖g z‖ₑ ^ (2 : ℕ)) :=
    (Lp.stronglyMeasurable g).measurable.enorm.pow_const _
  calc
    _ = ∫⁻ v, (density H v) * ‖g (shapeCoordinate v)‖ₑ ^ (2 : ℕ)
        ∂H.hardMeasure.recoiling d P := by
      apply lintegral_congr
      intro v
      rw [weighted, enorm_mul, mul_pow, density, ENNReal.ofReal_pow (H.halfDensity_nonneg v.1)]
      have h : ‖(H.halfDensity v.1 : ℂ)‖ = H.halfDensity v.1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H.halfDensity_nonneg v.1)]
      rw [← ofReal_norm, h]
    _ = ∫⁻ v, ‖g (shapeCoordinate v)‖ₑ ^ (2 : ℕ)
        ∂(H.hardMeasure.recoiling d P).withDensity (density H) :=
      (lintegral_withDensity_eq_lintegral_mul _ (measurable_density H)
        (hg.comp shapeCoordinate_measurable)).symm
    _ = ∫⁻ z, ‖g z‖ₑ ^ (2 : ℕ) ∂shapeFillingMeasure H d P := by
      rw [← lintegral_map hg shapeCoordinate_measurable, map_shapeCoordinate]
    _ = _ := (enorm_Lp_sq g).symm

private theorem weighted_memLp (g : Lp ℂ 2 (shapeFillingMeasure H d P)) :
    MemLp (weighted H g) 2 (H.hardMeasure.recoiling d P) :=
  (memLp_two_iff (weighted_measurable H (Lp.stronglyMeasurable g).measurable).aestronglyMeasurable).mpr
    (by rw [weighted_square]; finiteness)

private def weightedClass (g : Lp ℂ 2 (shapeFillingMeasure H d P)) :
    Lp ℂ 2 (H.hardMeasure.recoiling d P) :=
  (weighted_memLp H d P g).toLp (weighted H g)

private theorem weightedClass_ae (g : Lp ℂ 2 (shapeFillingMeasure H d P)) :
    weightedClass H d P g =ᵐ[H.hardMeasure.recoiling d P] weighted H g :=
  (weighted_memLp H d P g).coeFn_toLp

/-- Isometry from all recoil-admitted shape and filling coefficients to the
physical recoil law, including all finite and infinite superpositions. -/
def recoilRead : Lp ℂ 2 (shapeFillingMeasure H d P) →ₗᵢ[ℂ]
    Lp ℂ 2 (H.hardMeasure.recoiling d P) where
  toFun := weightedClass H d P
  map_add' f g := by
    apply Lp.ext
    filter_upwards [weightedClass_ae H d P (f+g), weightedClass_ae H d P f,
      weightedClass_ae H d P g, Lp.coeFn_add (weightedClass H d P f) (weightedClass H d P g),
      weighted_ae H d P (Lp.coeFn_add f g)] with v h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅]
    exact mul_add _ _ _
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [weightedClass_ae H d P (a • f), weightedClass_ae H d P f,
      Lp.coeFn_smul a (weightedClass H d P f), weighted_ae H d P (Lp.coeFn_smul a f)]
      with v h₁ h₂ h₃ h₄
    change _ = ((a • weightedClass H d P f : Lp ℂ 2 (H.hardMeasure.recoiling d P)) :
      Coefficient (n := n) → ℂ) v
    rw [h₁, h₃, Pi.smul_apply, h₂, h₄]
    change _ * (a * _) = a * (_ * _)
    exact mul_left_comm _ _ _
  norm_map' g := by
    change ‖weightedClass H d P g‖ = ‖g‖
    have h : ‖weightedClass H d P g‖ₑ ^ (2 : ℕ) = ‖g‖ₑ ^ (2 : ℕ) := by
      rw [enorm_Lp_sq (weightedClass H d P g), ← weighted_square H d P g]
      exact lintegral_congr_ae ((weightedClass_ae H d P g).mono fun _ hv => congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) hv)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [ENNReal.toReal_pow, toReal_enorm] using congrArg ENNReal.toReal h)

theorem recoilRead_ae {f : Coefficient (n := n) → ℂ}
    (g : Lp ℂ 2 (shapeFillingMeasure H d P)) (hg : g =ᵐ[shapeFillingMeasure H d P] f) :
    recoilRead H d P g =ᵐ[H.hardMeasure.recoiling d P] fun v =>
      (H.halfDensity v.1 : ℂ) * f (shape v.1, v.2) :=
  (weightedClass_ae H d P g).trans (weighted_ae H d P hg)

end QG.Scalar.Binding.HardFibreProduct
