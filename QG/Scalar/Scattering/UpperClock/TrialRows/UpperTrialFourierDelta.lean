import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
import Mathlib.Analysis.Fourier.Inversion

/-! The single Fourier delta from averaging the translated trial
polynomial in its common position variable. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace FourierTransform Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private measurable_cis_delay norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

private theorem trialPhaseIntegral_eq (D : Space3 → ℂ) (b : Space3) :
    (∫ q : Space3, cis ⟪b,q⟫_ℝ * D q) = (𝓕⁻ D) ((2 * Real.pi)⁻¹ • b) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  dsimp only
  rw [real_inner_smul_right, real_inner_comm q b, ← mul_assoc, mul_inv_cancel₀ hp.ne',
    one_mul, smul_eq_mul, cis, mul_comm Complex.I]

/-- In the physical wave-vector convention, position averaging takes
the zero value of the total momentum-difference density, with the
three-dimensional Fourier normalization. -/
theorem trialFourierAverage (D : Space3 → ℂ)
    (hD : Integrable D) (hF : Integrable (𝓕⁻ D)) (hc : ContinuousAt D 0) :
    (∫ b : Space3, ∫ q : Space3, cis ⟪b,q⟫_ℝ * D q) =
      ((2 * Real.pi)^3 : ℝ) • D 0 := by
  have hp : 0 < 2 * Real.pi := by positivity
  simp_rw [trialPhaseIntegral_eq]
  rw [Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hp _)]
  congr 1
  have hF' : Integrable (𝓕 D) := by
    simpa only [Function.comp_def, Real.fourierInv_eq_fourier_neg, neg_neg] using hF.comp_neg
  have h := hD.fourier_fourierInv_eq hF' hc
  simpa [Real.fourier_eq] using h

section MomentumDifference

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]

private def spatialDifferenceEquiv : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun z := (z.1 - z.2, z.2)
  invFun z := (z.1 + z.2, z.2)
  left_inv := fun _ => by simp
  right_inv := fun _ => by simp
  measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd

private def trialDifferenceChart : Space3 × (Space3 × X) ≃ᵐ Space3 × (Space3 × X) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((spatialDifferenceEquiv.prodCongr (MeasurableEquiv.refl X)).trans MeasurableEquiv.prodAssoc)

local notation "ρ" => Measure.prod (volume : Measure Space3) ν
local notation "μ" => Measure.prod (volume : Measure Space3) ρ

private theorem trialDifferenceChart_preserving :
    MeasurePreserving (trialDifferenceChart (X := X)) μ μ := by
  have ha := measurePreserving_prodAssoc (volume : Measure Space3) (volume : Measure Space3) ν
  have hd : MeasurePreserving spatialDifferenceEquiv
      ((volume : Measure Space3).prod volume) ((volume : Measure Space3).prod volume) :=
    measurePreserving_sub_prod _ _
  exact ha.comp ((hd.prod (MeasurePreserving.id ν)).comp (ha.symm MeasurableEquiv.prodAssoc))

/-- Density of the incoming momentum minus the outgoing momentum.
Only one of the totals is eliminated. -/
def trialMomentumDifferenceDensity (F : Space3 × (Space3 × X) → ℂ) (d : Space3) : ℂ :=
  ∫ z : Space3 × X, F (d+z.1,z) ∂ρ

private theorem trialMomentumDifferenceDensity_integrable
    (F : Space3 × (Space3 × X) → ℂ) (hF : Integrable F μ) :
    Integrable (trialMomentumDifferenceDensity ν F) := by
  let e := trialDifferenceChart (X := X)
  exact ((trialDifferenceChart_preserving ν).symm e).integrable_comp_of_integrable hF
    |>.integral_prod_left

private theorem trialMomentumDifferenceDensity_phase
    (F : Space3 × (Space3 × X) → ℂ) (hF : Integrable F μ) (b : Space3) :
    (∫ z, cis ⟪b,z.1-z.2.1⟫_ℝ * F z ∂μ) =
      ∫ d : Space3, cis ⟪b,d⟫_ℝ * trialMomentumDifferenceDensity ν F d := by
  let e := trialDifferenceChart (X := X)
  let he : MeasurePreserving e μ μ := trialDifferenceChart_preserving ν
  have hFi : Integrable (F ∘ e.symm) μ := (he.symm e).integrable_comp_of_integrable hF
  let f (z : Space3 × (Space3 × X)) := cis ⟪b,z.1⟫_ℝ * F (e.symm z)
  have hf : Integrable f μ := by
    refine hFi.mono ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact (measurable_cis_delay (by fun_prop)).aestronglyMeasurable.mul hFi.aestronglyMeasurable
    · simp [f, norm_cis_delay]
  have heq : (fun z : Space3 × (Space3 × X) => cis ⟪b,z.1-z.2.1⟫_ℝ * F z) = f ∘ e := by
    funext z
    change cis ⟪b,z.1-z.2.1⟫_ℝ * F z = cis ⟪b,(e z).1⟫_ℝ * F (e.symm (e z))
    rw [e.symm_apply_apply]
    rfl
  have hcomp : (∫ z, (f ∘ e) z ∂μ) = ∫ z, f z ∂μ := he.integral_comp e.measurableEmbedding f
  rw [heq, hcomp, integral_prod _ hf]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun d =>
    integral_const_mul (cis ⟪b,d⟫_ℝ) (fun z : Space3 × X => F (d+z.1,z))

/-- The spatial average implements a single incoming-outgoing momentum
constraint on the original density. No additional Jacobian enters the
linear difference chart. -/
theorem trialFourierAverage_momentum (F : Space3 × (Space3 × X) → ℂ) (hF : Integrable F μ)
    (hFourier : Integrable (𝓕⁻ (trialMomentumDifferenceDensity ν F)))
    (hc : ContinuousAt (trialMomentumDifferenceDensity ν F) 0) :
    (∫ b : Space3, ∫ z, cis ⟪b,z.1-z.2.1⟫_ℝ * F z ∂μ) =
      ((2 * Real.pi)^3 : ℝ) • ∫ z : Space3 × X, F (z.1,z) ∂ρ := by
  simp_rw [trialMomentumDifferenceDensity_phase ν F hF]
  rw [trialFourierAverage _ (trialMomentumDifferenceDensity_integrable ν F hF) hFourier hc]
  simp only [trialMomentumDifferenceDensity, zero_add]

/-- Position-space absolute integrability is enough for Fourier
inversion. For the localized trial symbol it is supplied by the two
unlocalized Fourier factors in (L^2) and the bounded local factor. -/
theorem trialFourierAverage_momentum_of_integrable
    (F : Space3 × (Space3 × X) → ℂ) (hF : Integrable F μ)
    (hPos : Integrable (fun b : Space3 => ∫ z, cis ⟪b,z.1-z.2.1⟫_ℝ * F z ∂μ))
    (hc : ContinuousAt (trialMomentumDifferenceDensity ν F) 0) :
    (∫ b : Space3, ∫ z, cis ⟪b,z.1-z.2.1⟫_ℝ * F z ∂μ) =
      ((2 * Real.pi)^3 : ℝ) • ∫ z : Space3 × X, F (z.1,z) ∂ρ := by
  apply trialFourierAverage_momentum ν F hF _ hc
  have hs : ((2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by positivity
  apply (integrable_comp_smul_iff volume (𝓕⁻ (trialMomentumDifferenceDensity ν F)) hs).mp
  simpa only [trialMomentumDifferenceDensity_phase ν F hF, trialPhaseIntegral_eq] using hPos

omit [SFinite ν] in
/-- The density has a continuous representative at the constraint
whenever its translated sections are continuous and have one
integrable envelope near zero. -/
theorem trialMomentumDifferenceDensity_continuousAt
    (F : Space3 × (Space3 × X) → ℂ) (B : Space3 × X → ℝ)
    (hB : Integrable B ρ)
    (hm : ∀ᶠ d : Space3 in 𝓝 0, AEStronglyMeasurable (fun z => F (d+z.1,z)) ρ)
    (hb : ∀ᶠ d : Space3 in 𝓝 0, ∀ᵐ z ∂ρ, ‖F (d+z.1,z)‖ ≤ B z)
    (hc : ∀ᵐ z ∂ρ, ContinuousAt (fun d : Space3 => F (d+z.1,z)) 0) :
    ContinuousAt (trialMomentumDifferenceDensity ν F) 0 :=
  continuousAt_of_dominated hm hb hB hc

/-- Two square-integrable position factors and the bounded localized
factor suffice for the physical Fourier constraint. -/
theorem trialFourierAverage_momentum_of_two_factors
    (F : Space3 × (Space3 × X) → ℂ) (hF : Integrable F μ)
    {u v Z : Space3 → ℂ} {C : ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hZ : AEStronglyMeasurable Z volume)
    (hC : ∀ᵐ b ∂(volume : Measure Space3), ‖Z b‖ ≤ C)
    (hEq : ∀ᵐ b ∂(volume : Measure Space3),
      (∫ z, cis ⟪b,z.1-z.2.1⟫_ℝ * F z ∂μ) = (u b * v b) * Z b)
    (hc : ContinuousAt (trialMomentumDifferenceDensity ν F) 0) :
    (∫ b : Space3, ∫ z, cis ⟪b,z.1-z.2.1⟫_ℝ * F z ∂μ) =
      ((2 * Real.pi)^3 : ℝ) • ∫ z : Space3 × X, F (z.1,z) ∂ρ := by
  apply trialFourierAverage_momentum_of_integrable ν F hF _ hc
  have hi : Integrable (u * v) volume := hu.integrable_mul hv
  exact (hi.mul_bdd hZ hC).congr (hEq.mono fun _ h => h.symm)

end MomentumDifference

end QG.Scalar.Scattering
