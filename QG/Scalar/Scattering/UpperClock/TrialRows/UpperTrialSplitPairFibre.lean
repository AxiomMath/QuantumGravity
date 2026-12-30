import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! The split-phase cancellation in a fixed measured compact row. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private compactOperator_tendsto_zero_of_weak cis_sum integrable_cis_mul from
  QG.Scalar.Scattering.Radial.RadialPositionLimit
open private fibrePhase_norm from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
variable (ϑ : Cutoff) (firstNegative secondNegative : Bool)
variable {a b : X → Space3} {ω : X → ℝ}
variable (ha : Measurable a) (hb : Measurable b) (hω : Measurable ω)

/-- The split pair energy plus the contributions of the frozen groups. -/
def splitPairFibreEnergy (firstNegative secondNegative : Bool)
    (a b : X → Space3) (ω : X → ℝ) (z : X × Space3) : ℝ :=
  ω z.1 + splitPairEnergy firstNegative secondNegative (a z.1) (b z.1) z.2

include ha hb hω in
private theorem splitPairFibreEnergy_measurable :
    Measurable (splitPairFibreEnergy firstNegative secondNegative a b ω) := by
  unfold splitPairFibreEnergy splitPairEnergy
  fun_prop

include ϑ ha hb hω in
/-- Fourier decay on a product of the two-leg relative coordinate with
all frozen fibre coordinates. The mixed-sign degeneracy is discarded only
on a null set of those other measured coordinates. -/
theorem tendsto_splitPairFibre_oscillation
    (hP : ∀ᵐ x ∂μ, firstNegative ≠ secondNegative → b x+a x ≠ 0)
    {f : X × Space3 → ℂ} (hm : Measurable f) (hi : Integrable f (μ.prod volume)) :
    Tendsto (fun t : ℝ => ∫ z,
      cis (-(t * splitPairFibreEnergy firstNegative secondNegative a b ω z)) * f z ∂μ.prod volume)
      (cocompact ℝ) (𝓝 0) := by
  let E := splitPairFibreEnergy firstNegative secondNegative a b ω
  have hE : Measurable E := splitPairFibreEnergy_measurable firstNegative secondNegative ha hb hω
  let G (t : ℝ) (z : X × Space3) := cis (-(t * E z)) * f z
  have hI (t : ℝ) : Integrable (G t) (μ.prod volume) := integrable_cis_mul (hE.const_mul t).neg hi
  let B (t : ℝ) (x : X) := ∫ q : Space3, G t (x,q)
  have hBm (t : ℝ) : AEStronglyMeasurable (B t) μ := (hI t).aestronglyMeasurable.integral_prod_right'
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hl : Tendsto (fun t => ∫ x, B t x ∂μ) (cocompact ℝ) (𝓝 (∫ _ : X, 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ∫ q : Space3, ‖f (x,q)‖) (Eventually.of_forall hBm)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) hi.integral_norm_prod_left ?_
    · simpa only [B, G, norm_mul, fibrePhase_norm, one_mul] using
        norm_integral_le_integral_norm (fun q : Space3 => G t (x,q))
    · filter_upwards [hP, hi.prod_right_ae] with x hx hix
      have r := tendsto_splitPair_oscillation ϑ firstNegative secondNegative (a x) (b x) hx
        (hm.comp (measurable_const.prodMk measurable_id)) hix
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine (tendsto_zero_iff_norm_tendsto_zero.mp r).congr fun t => ?_
      have he (q : Space3) : G t (x,q) = cis (-(t * ω x)) *
          (cis (-(t * splitPairEnergy firstNegative secondNegative (a x) (b x) q)) * f (x,q)) := by
        simp only [G, E, splitPairFibreEnergy, mul_add, neg_add, cis_sum, mul_assoc]
      simp only [B, he, integral_const_mul, norm_mul, fibrePhase_norm, one_mul, Function.comp_apply, id_eq]
  rw [integral_zero] at hl
  exact hl.congr fun t => (integral_prod _ (hI t)).symm

section Action

local notation "ν" => Measure.prod μ (volume : Measure Space3)

/-- The physical split-phase multiplier on the original relative product
measure, including the time phase from the frozen groups. -/
def splitPairFibrePhase (t : ℝ) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  trialPhaseIsometry ν ((splitPairFibreEnergy_measurable firstNegative secondNegative ha hb hω).const_mul t).neg

include ϑ in
theorem splitPairFibrePhase_weak
    (hP : ∀ᵐ x ∂μ, firstNegative ≠ secondNegative → b x+a x ≠ 0)
    (u w : Lp ℂ 2 ν) :
    Tendsto (fun t : ℝ => ⟪w, splitPairFibrePhase μ firstNegative secondNegative ha hb hω t u⟫_ℂ)
      (cocompact ℝ) (𝓝 0) := by
  let f (z : X × Space3) := conj (w z) * u z
  have hi : Integrable f ν := (Lp.memLp w).star.integrable_mul (Lp.memLp u)
  let g := hi.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[ν] g := hi.aestronglyMeasurable.ae_eq_mk
  refine (tendsto_splitPairFibre_oscillation μ ϑ firstNegative secondNegative ha hb hω hP
    hi.aestronglyMeasurable.measurable_mk (hi.congr hfg)).congr fun t => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hfg, trialPhaseIsometry_ae ν
    ((splitPairFibreEnergy_measurable firstNegative secondNegative ha hb hω).const_mul t).neg u]
    with z hfgz hz
  change f z = g z at hfgz
  change cis (-(t * splitPairFibreEnergy firstNegative secondNegative a b ω z)) * g z =
    ⟪w z, (trialPhaseIsometry ν _ u) z⟫_ℂ
  rw [← hfgz, hz, RCLike.inner_apply]
  simp only [f, Pi.neg_apply]
  ring

include ϑ in
/-- A compact row kills a fixed split group in norm at either signed end.
The row may map into any outgoing Hilbert space and need not preserve count. -/
theorem compact_splitPairFibrePhase_tendsto {H : Hilbert}
    (hP : ∀ᵐ x ∂μ, firstNegative ≠ secondNegative → b x+a x ≠ 0)
    (T : Lp ℂ 2 ν →L[ℂ] H.E) (hT : IsCompactOperator T) (u : Lp ℂ 2 ν) :
    Tendsto (fun t : ℝ => T (splitPairFibrePhase μ firstNegative secondNegative ha hb hω t u))
      (cocompact ℝ) (𝓝 0) :=
  compactOperator_tendsto_zero_of_weak T hT
    (Eventually.of_forall fun t => ((splitPairFibrePhase μ firstNegative secondNegative ha hb hω t).norm_map u).le)
    (splitPairFibrePhase_weak μ ϑ firstNegative secondNegative ha hb hω hP u)

end Action

end QG.Scalar.Scattering
