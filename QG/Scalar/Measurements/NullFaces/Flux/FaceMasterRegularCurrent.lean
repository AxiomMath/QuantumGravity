import QG.Scalar.Measurements.NullFaces.Flux.FaceLocalizedWardGreen
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The original equatorial master current in the regular radial form
and its order-zero dual. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel.Null

local instance faceMasterSpeciesCountable : Countable Species :=
  Function.Injective.countable (f := fun s : Species =>
    match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance faceMasterModeCountable : Countable ModeIndex :=
  Countable.of_equiv _ QG.Scalar.Barriers.modeEquiv

local instance faceMasterModeMeasurable : MeasurableSpace ModeIndex := ⊤
local instance faceMasterModeSingleton : MeasurableSingletonClass ModeIndex := ⟨fun _ => trivial⟩

/-- Counting measure on all original real harmonics and Lebesgue measure
on the open conformal half-line. -/
def faceMasterRadialMeasure : Measure (ModeIndex × ℝ) :=
  Measure.count.prod (volume.restrict (Ioi 0))

abbrev FaceMasterRadialL2 := Lp ℝ 2 faceMasterRadialMeasure

abbrev FaceMasterFormAmbient :=
  WithLp 2 (FaceMasterRadialL2 × WithLp 2 (FaceMasterRadialL2 × FaceMasterRadialL2))

def faceMasterProfile (f : Profile) (a : ModeIndex × ℝ) : ℝ := f a.1 a.2

def faceMasterRadialDerivative (f : Profile) : Profile := fun j => deriv (f j)

/-- The original corrected monopole, dipole and centrifugal orders. -/
def faceMasterCentrifugal (positive : Bool) (f : Profile) : Profile := fun j r =>
  let n : ℝ := order positive j
  Real.sqrt (n * (n + 1)) * (f j r / r)

structure FaceMasterFormDomain (positive : Bool) (f : Profile) : Prop where
  value : MemLp (faceMasterProfile f) 2 faceMasterRadialMeasure
  radial : MemLp (faceMasterProfile (faceMasterRadialDerivative f)) 2 faceMasterRadialMeasure
  angular : MemLp (faceMasterProfile (faceMasterCentrifugal positive f)) 2 faceMasterRadialMeasure

/-- The three components of the inhomogeneous regular radial form
(1-partial_r^2+n(n+1)/r^2). -/
def faceMasterFormCoordinates {positive : Bool} {f : Profile}
    (hf : FaceMasterFormDomain positive f) : FaceMasterFormAmbient :=
  WithLp.toLp 2 (hf.value.toLp _, WithLp.toLp 2 (hf.radial.toLp _, hf.angular.toLp _))

/-- The form closure of smooth, compact annular master configurations
with finitely many angular modes. -/
def faceMasterRegularForm (positive : Bool) : Submodule ℝ FaceMasterFormAmbient :=
  (Submodule.span ℝ
    {u | ∃ (f : Profile) (hf : FaceMasterFormDomain positive f),
      smoothList f (Ioi 0) ∧ (Function.support f).Finite ∧
        u = faceMasterFormCoordinates hf}).topologicalClosure

theorem faceMasterFormCoordinates_mem {positive : Bool} {f : Profile}
    (hf : FaceMasterFormDomain positive f) (hs : smoothList f (Ioi 0))
    (hfin : (Function.support f).Finite) :
    faceMasterFormCoordinates hf ∈ faceMasterRegularForm positive :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f,hf,hs,hfin,rfl⟩)

/-- The momentum in the order-zero master norm acts as a continuous
functional on the regular order-one form. This is the original L² pairing. -/
def faceMasterMomentumDual (positive : Bool) (p : FaceMasterRadialL2) :
    faceMasterRegularForm positive →L[ℝ] ℝ :=
  (innerSL ℝ p).comp ((WithLp.fstL 2 ℝ _ _).comp (faceMasterRegularForm positive).subtypeL)

private theorem faceMaster_inner_ae {f g : Profile}
    (hf : MemLp (faceMasterProfile f) 2 faceMasterRadialMeasure)
    (hg : MemLp (faceMasterProfile g) 2 faceMasterRadialMeasure) :
    (fun a : ModeIndex × ℝ => ⟪hf.toLp _ a, hg.toLp _ a⟫_ℝ)
      =ᵐ[faceMasterRadialMeasure] fun a => f a.1 a.2 * g a.1 a.2 := by
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with a ha hb
  rw [ha, hb]
  exact real_inner_comm _ _

private theorem faceMaster_integral_as_sum {F : ModeIndex × ℝ → ℝ}
    (hF : Integrable F faceMasterRadialMeasure) :
    (∫ a, F a ∂faceMasterRadialMeasure) = ∑' j, ∫ r in Ioi (0 : ℝ), F (j,r) := by
  unfold faceMasterRadialMeasure at hF ⊢
  rw [integral_prod _ hF]
  convert integral_countable hF.integral_prod_left using 1
  simp [measureReal_def]

/-- The actual supported master current is bounded by the order-one
probe norm times the order-zero label norm, with constant one. -/
theorem faceMasterCauchySigma_orderOne {positive : Bool} {B : ℝ} {y z : FaceMasterCauchy}
    (hy : FaceMasterFormDomain positive y.1)
    (hRegular : faceMasterFormCoordinates hy ∈ faceMasterRegularForm positive)
    (hpY : MemLp (faceMasterProfile y.2) 2 faceMasterRadialMeasure)
    (hqZ : MemLp (faceMasterProfile z.1) 2 faceMasterRadialMeasure)
    (hpZ : MemLp (faceMasterProfile z.2) 2 faceMasterRadialMeasure)
    (hs : ∀ j r, r ∈ Ioi (0 : ℝ) \ Ioo 0 B → z.1 j r = 0 ∧ z.2 j r = 0) :
    |faceMasterCauchySigma B y z| ≤
      Real.sqrt (‖faceMasterFormCoordinates hy‖ ^ 2 + ‖hpY.toLp _‖ ^ 2) *
        Real.sqrt (‖hqZ.toLp _‖ ^ 2 + ‖faceMasterMomentumDual positive (hpZ.toLp _)‖ ^ 2) := by
  let qY : faceMasterRegularForm positive := ⟨faceMasterFormCoordinates hy,hRegular⟩
  let pZ := faceMasterMomentumDual positive (hpZ.toLp _)
  have h1 : pZ qY = ⟪hy.value.toLp _, hpZ.toLp _⟫_ℝ := by
    change ⟪hpZ.toLp _, hy.value.toLp _⟫_ℝ = _
    exact real_inner_comm _ _
  have h2 : faceMasterCauchySigma B y z = pZ qY - ⟪hpY.toLp _, hqZ.toLp _⟫_ℝ := by
    have hq := faceMaster_inner_ae hy.value hpZ
    have hp := faceMaster_inner_ae hpY hqZ
    have hIq := (L2.integrable_inner (𝕜 := ℝ) (hy.value.toLp _) (hpZ.toLp _)).congr hq
    have hIp := (L2.integrable_inner (𝕜 := ℝ) (hpY.toLp _) (hqZ.toLp _)).congr hp
    rw [h1, L2.inner_def, L2.inner_def, integral_congr_ae hq, integral_congr_ae hp,
      ← integral_sub hIq hIp]
    rw [faceMaster_integral_as_sum
      (F := fun a => y.1 a.1 a.2 * z.2 a.1 a.2 - y.2 a.1 a.2 * z.1 a.1 a.2) (hIq.sub hIp)]
    unfold faceMasterCauchySigma
    have hg (j : ModeIndex) :
        ∫ r in Ioo 0 B, (y.1 j r * z.2 j r - y.2 j r * z.1 j r) =
          ∫ r in Ioi 0, (y.1 j r * z.2 j r - y.2 j r * z.1 j r) := by
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ h => h.1) fun r hr => ?_
      rw [(hs j r hr).1, (hs j r hr).2, mul_zero, mul_zero, sub_self]
    exact tsum_congr hg
  rw [h2]
  have h₁ : |pZ qY| ≤ ‖pZ‖ * ‖qY‖ := pZ.le_opNorm qY
  have h₂ : |⟪hpY.toLp _, hqZ.toLp _⟫_ℝ| ≤ ‖hpY.toLp _‖ * ‖hqZ.toLp _‖ :=
    abs_real_inner_le_norm _ _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2))
    ![‖qY‖, ‖hpY.toLp _‖] ![‖pZ‖, ‖hqZ.toLp _‖]
  calc
    _ ≤ |pZ qY| + |⟪hpY.toLp _, hqZ.toLp _⟫_ℝ| := abs_sub _ _
    _ ≤ ‖qY‖ * ‖pZ‖ + ‖hpY.toLp _‖ * ‖hqZ.toLp _‖ := by rw [mul_comm ‖qY‖]; exact add_le_add h₁ h₂
    _ ≤ _ := by simpa [Fin.sum_univ_two, qY, pZ, add_comm (‖pZ‖ ^ 2)] using hcs

private def faceMasterEnvelope (R : ℝ) (a : ModeIndex → ℝ) (x : ModeIndex × ℝ) : ℝ :=
  a x.1 * (Ioo (0 : ℝ) R).indicator (fun _ => 1) x.2

private theorem faceMasterEnvelope_memLp (R : ℝ) (a : ModeIndex → ℝ)
    (ha : Summable (fun j => (a j)^2)) :
    MemLp (faceMasterEnvelope R a) 2 faceMasterRadialMeasure := by
  refine (memLp_two_iff_integrable_sq ?_).2 ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine (measurable_from_top.comp measurable_fst : Measurable (fun x : ModeIndex × ℝ => a x.1)).mul ?_
    exact (measurable_const.indicator measurableSet_Ioo).comp measurable_snd
  · have hCount : Integrable (fun j => (a j)^2) Measure.count :=
      integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ha)
    have hRadius : Integrable ((Ioo (0 : ℝ) R).indicator (fun _ => (1 : ℝ)))
        (volume.restrict (Ioi 0)) := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      refine integrableOn_const (ne_of_lt ?_)
      calc
        volume.restrict (Ioi (0 : ℝ)) (Ioo 0 R) ≤ volume (Ioo 0 R) := Measure.restrict_le_self _
        _ < ⊤ := by simp [Real.volume_Ioo]
    unfold faceMasterRadialMeasure
    convert hCount.mul_prod hRadius using 1
    funext x
    by_cases hx : x.2 ∈ Ioo 0 R <;> simp [faceMasterEnvelope, hx]

private theorem faceMasterEnvelope_norm_sq {R : ℝ} (hR : 0 ≤ R) (a : ModeIndex → ℝ)
    (ha : Summable (fun j => (a j)^2)) :
    ‖(faceMasterEnvelope_memLp R a ha).toLp _‖ ^ 2 = R * ∑' j, (a j)^2 := by
  let h := faceMasterEnvelope_memLp R a ha
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (fun x => ⟪h.toLp _ x,h.toLp _ x⟫_ℝ) =ᵐ[faceMasterRadialMeasure]
      fun x => (a x.1)^2 * (Ioo (0 : ℝ) R).indicator (fun _ => 1) x.2 := by
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
    by_cases hr : x.2 ∈ Ioo 0 R <;> simp [faceMasterEnvelope, hr, sq_abs]
  change (∫ x, ⟪h.toLp _ x,h.toLp _ x⟫_ℝ ∂faceMasterRadialMeasure) = _
  rw [integral_congr_ae he, faceMasterRadialMeasure]
  have hprod := integral_prod_mul (μ := (Measure.count : Measure ModeIndex))
    (ν := volume.restrict (Ioi (0 : ℝ))) (fun j => (a j)^2) ((Ioo (0 : ℝ) R).indicator (fun _ => (1 : ℝ)))
  refine hprod.trans ?_
  have hCount : Integrable (fun j => (a j)^2) Measure.count :=
    integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ha)
  rw [integral_countable hCount, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (fun _ hr => hr.1), setIntegral_const]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hR, mul_comm]

/-- Squared norm from a square-summed angular majorant on the compact
radial support. The resulting constant is independent of the number of
modes and of the distance of their support from the vertex. -/
theorem faceMasterRadialL2_of_envelope {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (a : ModeIndex → ℝ) (ha : Summable (fun j => (a j)^2)) (ha₀ : ∀ j, 0 ≤ a j)
    (f : Profile) (hm : ∀ j, Measurable (f j))
    (hf : ∀ j r, 0 < r → |f j r| ≤ A * (Ioo (0 : ℝ) R).indicator (fun _ => a j) r) :
    ∃ h : MemLp (faceMasterProfile f) 2 faceMasterRadialMeasure,
      ‖h.toLp _‖ ^ 2 ≤ A^2 * (R * ∑' j, (a j)^2) := by
  let hM := faceMasterEnvelope_memLp R a ha
  let hAM := hM.const_mul A
  have hpos : ∀ᵐ x : ModeIndex × ℝ ∂faceMasterRadialMeasure, 0 < x.2 := by
    have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 < r :=
      ae_restrict_mem measurableSet_Ioi
    exact Measure.quasiMeasurePreserving_snd.ae hr
  have hBound : ∀ᵐ x : ModeIndex × ℝ ∂faceMasterRadialMeasure,
      ‖faceMasterProfile f x‖ ≤ ‖A * faceMasterEnvelope R a x‖ := by
    filter_upwards [hpos] with x hx
    have hb := hf x.1 x.2 hx
    by_cases hr : x.2 ∈ Ioo (0 : ℝ) R
    · simpa only [faceMasterProfile, faceMasterEnvelope, Real.norm_eq_abs, indicator_of_mem hr,
        mul_one, abs_of_nonneg (mul_nonneg hA (ha₀ x.1))] using hb
    · simpa only [faceMasterProfile, faceMasterEnvelope, Real.norm_eq_abs, indicator_of_notMem hr,
        mul_zero, abs_zero] using hb
  have h : MemLp (faceMasterProfile f) 2 faceMasterRadialMeasure :=
    hAM.mono (measurable_from_prod_countable_right hm).aestronglyMeasurable hBound
  refine ⟨h, ?_⟩
  have hEq : hAM.toLp _ = A • hM.toLp _ := by
    apply Lp.ext
    filter_upwards [hAM.coeFn_toLp, hM.coeFn_toLp, Lp.coeFn_smul A (hM.toLp _)] with x hx hy hz
    rw [hx, hz, Pi.smul_apply, hy, smul_eq_mul]
  have hn : ‖h.toLp _‖ ≤ ‖hAM.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hBound, h.coeFn_toLp, hAM.coeFn_toLp] with x hx hy hz
    rw [hy,hz]
    exact hx
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [hEq, norm_smul, Real.norm_of_nonneg hA, mul_pow, faceMasterEnvelope_norm_sq hR a ha] at hsq
  exact hsq

/-- A joint envelope for the actual configuration, its two regular form
terms and the canonical momentum implies the order-one estimate. -/
theorem faceMasterOrderOne_of_envelopes (positive : Bool) (y : FaceMasterCauchy)
    {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (a : ModeIndex → ℝ) (ha : Summable (fun j => (a j)^2)) (ha₀ : ∀ j, 0 ≤ a j)
    (hQ : ∀ j, Measurable (y.1 j)) (hD : ∀ j, Measurable (faceMasterRadialDerivative y.1 j))
    (hP : ∀ j, Measurable (y.2 j))
    (hEnvelope : ∀ j r, 0 < r →
      let d := A * (Ioo (0 : ℝ) R).indicator (fun _ => a j) r
      |y.1 j r| ≤ d ∧ |faceMasterRadialDerivative y.1 j r| ≤ d ∧
        |faceMasterCentrifugal positive y.1 j r| ≤ d ∧ |y.2 j r| ≤ d) :
    ∃ (hy : FaceMasterFormDomain positive y.1)
      (hp : MemLp (faceMasterProfile y.2) 2 faceMasterRadialMeasure),
      Real.sqrt (‖faceMasterFormCoordinates hy‖ ^ 2 + ‖hp.toLp _‖ ^ 2) ≤
        (2 * Real.sqrt (R * ∑' j, (a j)^2)) * A := by
  have hAngular (j : ModeIndex) : Measurable (faceMasterCentrifugal positive y.1 j) :=
    measurable_const.mul ((hQ j).div measurable_id)
  obtain ⟨hq, hqN⟩ := faceMasterRadialL2_of_envelope hR hA a ha ha₀ _ hQ
    (fun j r hr => (hEnvelope j r hr).1)
  obtain ⟨hd, hdN⟩ := faceMasterRadialL2_of_envelope hR hA a ha ha₀ _ hD
    (fun j r hr => (hEnvelope j r hr).2.1)
  obtain ⟨hc, hcN⟩ := faceMasterRadialL2_of_envelope hR hA a ha ha₀ _ hAngular
    (fun j r hr => (hEnvelope j r hr).2.2.1)
  obtain ⟨hp, hpN⟩ := faceMasterRadialL2_of_envelope hR hA a ha ha₀ _ hP
    (fun j r hr => (hEnvelope j r hr).2.2.2)
  refine ⟨⟨hq,hd,hc⟩, hp, ?_⟩
  let S := R * ∑' j, (a j)^2
  have hS : 0 ≤ S := mul_nonneg hR (tsum_nonneg fun _ => sq_nonneg _)
  have hNorm : ‖faceMasterFormCoordinates (FaceMasterFormDomain.mk hq hd hc)‖ ^ 2 =
      ‖hq.toLp _‖ ^ 2 + (‖hd.toLp _‖ ^ 2 + ‖hc.toLp _‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖hq.toLp _‖ ^ 2 + ‖WithLp.toLp 2 (hd.toLp _, hc.toLp _)‖ ^ 2) ^ 2 = _
    rw [WithLp.prod_norm_eq_of_L2]
    rw [Real.sq_sqrt (by positivity)]
    change _ + Real.sqrt (‖hd.toLp _‖ ^ 2 + ‖hc.toLp _‖ ^ 2) ^ 2 = _
    rw [Real.sq_sqrt (by positivity)]
  apply (Real.sqrt_le_sqrt (y := (2 * Real.sqrt S * A)^2) ?_).trans_eq (Real.sqrt_sq (by positivity))
  rw [hNorm, mul_pow, mul_pow, Real.sq_sqrt hS]
  change _ ≤ (2 : ℝ)^2 * (R * ∑' j, (a j)^2) * A^2
  linarith only [hqN, hdN, hcN, hpN]

end QG.Scalar.Laboratory
