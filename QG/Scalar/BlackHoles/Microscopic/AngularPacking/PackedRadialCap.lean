import QG.Scalar.BlackHoles.Microscopic.AngularPacking.AngularLineFourier
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles

/-! The physical clock cap on the exact finite angular time interval. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Microscopic

open private plateauCut plateauCut_spec from QG.Scalar.BlackHoles.Records.OpticalTransport.Aperture
open private physicalTaper_bound physicalTaper_measurable taperedIntegrable
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private taper_memLp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveTimeProjection

def packingTaper : ℝ → ℝ := plateauCut 0.5 0.8 1.2 2

theorem packingTaper_window : Driven.positivePlateau packingTaper 0.5 0.8 1.2 2 :=
  plateauCut_spec (by norm_num) (by norm_num)

def scaledPackingTaper (s : IdleLaw.Setting) : ℝ → ℝ :=
  fun k => packingTaper (k / reserve s)

theorem scaledPackingTaper_band (s : IdleLaw.Setting) (hs : 0 < reserve s) :
    positiveBand (fun k => (scaledPackingTaper s k : ℂ)) ∧
      ∀ k, scaledPackingTaper s k ∈ Icc 0 1 := by
  let c : Wave := fun k => scaledPackingTaper s k
  have hsmooth (n : ℕ) : ContDiff ℝ n c :=
    Complex.ofRealCLM.contDiff.comp ((packingTaper_window.1 n).comp
      (contDiff_id.div_const (reserve s)))
  have hsupport : tsupport c ⊆ Icc (reserve s / 2) (2 * reserve s) := by
    apply closure_minimal _ isClosed_Icc
    intro k hk
    have hnon : packingTaper (k / reserve s) ≠ 0 := by
      intro h
      exact hk (by simp [c, scaledPackingTaper, h])
    have h := packingTaper_window.2.2.2 (subset_tsupport _ hnon)
    exact ⟨by linarith [(le_div_iff₀ hs).mp h.1], (div_le_iff₀ hs).mp h.2⟩
  exact ⟨⟨hsmooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupport,
      fun k hk => (by positivity : 0 < reserve s / 2).trans_le (hsupport hk).1⟩,
    fun k => packingTaper_window.2.1 (k / reserve s)⟩

private abbrev packingWindow (s : IdleLaw.Setting) : Set ℝ :=
  Icc (-r s.1 ^ 4) (r s.1 ^ 4)

private theorem lineRealTaper_selfAdjoint (χ : ℝ → ℝ) (hχ : Measurable (fun t => (χ t : ℂ)))
    (hbound : ∀ t, ‖(χ t : ℂ)‖ ≤ 1) :
    (lineTaper hχ hbound).adjoint = lineTaper hχ hbound := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lineTaper_ae hχ hbound v, lineTaper_ae hχ hbound u] with k hv hu
  rw [hv, hu, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

private def windowGate (s : IdleLaw.Setting) : Op lineHilbert :=
  lineTaper (measurable_const.indicator (s := packingWindow s) measurableSet_Icc)
    (show ∀ k, ‖(packingWindow s).indicator (1 : Wave) k‖ ≤ 1 by
      intro k
      by_cases hk : k ∈ packingWindow s
      · rw [indicator_of_mem hk]
        exact le_of_eq (norm_one (α := ℂ))
      · rw [indicator_of_notMem hk, norm_zero]
        exact zero_le_one)

private theorem windowGate_ae (s : IdleLaw.Setting) (u : LineL2) :
    windowGate s u =ᵐ[volume] (packingWindow s).indicator u := by
  refine (lineTaper_ae _ _ u).trans (ae_of_all _ fun k => ?_)
  change (packingWindow s).indicator (1 : Wave) k * u k = (packingWindow s).indicator u k
  by_cases hk : k ∈ packingWindow s
  · rw [indicator_of_mem hk, indicator_of_mem hk]
    exact one_mul _
  · rw [indicator_of_notMem hk, indicator_of_notMem hk, zero_mul]

private theorem windowGate_selfAdjoint (s : IdleLaw.Setting) : (windowGate s).adjoint = windowGate s := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [windowGate_ae s v, windowGate_ae s u] with k hv hu
  by_cases hk : k ∈ packingWindow s <;> simp [hv, hu, hk]

private theorem windowGate_idem (s : IdleLaw.Setting) (u : LineL2) :
    windowGate s (windowGate s u) = windowGate s u := by
  apply Lp.ext
  filter_upwards [windowGate_ae s (windowGate s u), windowGate_ae s u] with k hk hu
  by_cases hp : k ∈ packingWindow s <;> simp [hk, hu, hp]

private abbrev stockTaper (s : IdleLaw.Setting) (h : 0 < reserve s) : Op lineHilbert :=
  lineTaper (physicalTaper_measurable (scaledPackingTaper_band s h).1)
    (physicalTaper_bound (scaledPackingTaper_band s h).2)

/-- The tapered clock analysis clipped to the original finite time
window. -/
def packedRadialRead (s : IdleLaw.Setting) (h : 0 < reserve s) : Op lineHilbert :=
  (windowGate s).comp ((angularLineAnalysis : Op lineHilbert).comp (stockTaper s h))

theorem packedRadialRead_ae (s : IdleLaw.Setting) (h : 0 < reserve s) (u : LineL2) :
    packedRadialRead s h u =ᵐ[volume]
      (packingWindow s).indicator (Driven.Bplus (fun k => (scaledPackingTaper s k : ℂ) * u k)) := by
  let χ := scaledPackingTaper s
  let z := stockTaper s h u
  let f : Wave := fun k => (χ k : ℂ) * u k
  have hm := physicalTaper_measurable (scaledPackingTaper_band s h).1
  have hb := physicalTaper_bound (scaledPackingTaper_band s h).2
  have hz : z =ᵐ[volume] f := lineTaper_ae hm hb u
  have hf : Integrable f := taperedIntegrable (scaledPackingTaper_band s h).1.2.1
    (taper_memLp hm hb u)
  have hB : Driven.Bplus z = Driven.Bplus f := by
    funext b
    unfold Driven.Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [hz] with k hk
    rw [hk]
  filter_upwards [windowGate_ae s (angularLineAnalysis z),
    angularLineAnalysis_Bplus z (hf.congr hz.symm)] with k hk hB'
  change windowGate s (angularLineAnalysis z) k = _
  by_cases hp : k ∈ packingWindow s
  · rw [hk, indicator_of_mem hp, indicator_of_mem hp, hB', hB]
  · rw [hk, indicator_of_notMem hp, indicator_of_notMem hp]

/-- The positive finite-window cap on the entire radial input space. -/
def packedRadialCap (s : IdleLaw.Setting) (h : 0 < reserve s) : Op lineHilbert :=
  (packedRadialRead s h).adjoint.comp (packedRadialRead s h)

private theorem packedRadialCap_apply (s : IdleLaw.Setting) (h : 0 < reserve s) (u : LineL2) :
    packedRadialCap s h u = stockTaper s h (angularLineAnalysis.symm (packedRadialRead s h u)) := by
  unfold packedRadialCap
  rw [ContinuousLinearMap.comp_apply]
  have ha : (packedRadialRead s h).adjoint =
      (stockTaper s h).comp ((angularLineAnalysis.symm : Op lineHilbert).comp (windowGate s)) := by
    unfold packedRadialRead
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      LinearIsometryEquiv.adjoint_eq_symm, windowGate_selfAdjoint, lineRealTaper_selfAdjoint,
      ContinuousLinearMap.comp_assoc]
  rw [ha]
  change stockTaper s h (angularLineAnalysis.symm
    (windowGate s (windowGate s (angularLineAnalysis (stockTaper s h u))))) = _
  rw [windowGate_idem]
  rfl

theorem packedRadialCap_ae (s : IdleLaw.Setting) (h : 0 < reserve s) (u : LineL2) :
    packedRadialCap s h u =ᵐ[volume] radialCap s packingTaper u := by
  let w := packedRadialRead s h u
  let p := angularLineAnalysis.symm w
  let B := Driven.Bplus (fun k => (scaledPackingTaper s k : ℂ) * u k)
  have hw : (w : Wave) =ᵐ[volume] (packingWindow s).indicator B := packedRadialRead_ae s h u
  let : IsFiniteMeasure (volume.restrict (packingWindow s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hwin : IntegrableOn (w : Wave) (packingWindow s) :=
    ((Lp.memLp w).restrict (s := packingWindow s)).integrable (by norm_num)
  have he : (packingWindow s).indicator (w : Wave) =ᵐ[volume] (w : Wave) := by
    filter_upwards [hw] with k hk
    by_cases hp : k ∈ packingWindow s <;> simp [hp, hk]
  have hi : Integrable (w : Wave) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hwin).congr he
  have hp := angularLineAnalysis_symm_integral w hi
  rw [packedRadialCap_apply]
  filter_upwards [lineTaper_ae (physicalTaper_measurable (scaledPackingTaper_band s h).1)
    (physicalTaper_bound (scaledPackingTaper_band s h).2) p, hp] with k hk hp
  change (stockTaper s h p) k = _
  rw [hk, show p k = _ from hp]
  have heq : (fun t => cis (-k * t) * w t) =ᵐ[volume]
      (packingWindow s).indicator (fun t => cis (-t * k) * B t) := by
    filter_upwards [hw] with t ht
    by_cases hp : t ∈ packingWindow s <;> simp [hp, ht, mul_comm k t]
  rw [integral_congr_ae heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self (by positivity : 0 ≤ r s.1 ^ 4))]
  rfl

end QG.Scalar.Microscopic
