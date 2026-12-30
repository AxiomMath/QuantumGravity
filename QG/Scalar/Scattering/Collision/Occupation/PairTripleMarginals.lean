import QG.Scalar.Scattering.PhaseSpace.PairTripleConservation
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkRowBound
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkSupport

/-! Spectral marginal domination for the original mark with an asymmetric square bound. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local instance pairTripleMarginalsPhaseTwoFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem appendMarkedMomentum_preserving' :
    MeasurePreserving (fun z : Shell 2 × Space3 => appendMarkedMomentum z.1 z.2) volume volume := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  exact (fin_append_volume_preserving (V := Space3) 2 1).comp
    ((MeasurePreserving.id (volume : Measure (Shell 2))).prod
      ((volume_preserving_funUnique (Fin 1) Space3).symm e))

/-- The outgoing spectral measure in its full-total, marked-leg, and
hard-pair-angle coordinates. -/
theorem lintegral_tripleHardSpectral {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q, F q ∂tripleHardSpectral) = ∫⁻ P : Four, ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k) * F (markedTripleAtTotal P k n) ∂phaseTwo := by
  let ψ := fun z : Shell 2 × Space3 => appendMarkedMomentum z.1 z.2
  have hψ : Measurable ψ := appendMarkedMomentum_preserving'.measurable
  let G := fun q : Shell 3 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q) * F q
  have hW : Measurable (fun q : Shell 3 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)) := by
    unfold onShell legMeasure; fun_prop
  have hG : Measurable G := hW.mul hF
  have hψCut : ψ ⁻¹' tripleHardTimelike = pairTimelike ×ˢ univ := by
    ext z
    simp [ψ, tripleHardTimelike, appendMarkedMomentum]
  have hGψ : Measurable (fun z : Shell 2 × Space3 => G (ψ z)) := hG.comp hψ
  calc
    _ = ∫⁻ q in tripleHardTimelike, G q := by
      rw [tripleHardSpectral, lintegral_withDensity_eq_lintegral_mul _ hW hF]
      rfl
    _ = ∫⁻ z in pairTimelike ×ˢ univ, G (ψ z) := by
      rw [← hψCut]
      exact (appendMarkedMomentum_preserving'.setLIntegral_comp_preimage
        isOpen_tripleHardTimelike.measurableSet hG).symm
    _ = ∫⁻ k : Space3, ∫⁻ p in pairTimelike,
        ENNReal.ofReal ((2 * Real.pi)^4 * onShell p * legMeasure k) * F (appendMarkedMomentum p k) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm' _ hGψ]
      have hshell (p : Shell 2) (k : Space3) :
          onShell (appendMarkedMomentum p k) = onShell p * legMeasure k := by
        simp only [onShell, Fin.prod_univ_three, Fin.prod_univ_two]
        rfl
      simp only [G, ψ, hshell, mul_assoc]
    _ = _ := by
      have h := lintegral_threeBody_pairTimelike (hF.comp hψ)
      exact h.trans (lintegral_congr fun P => lintegral_congr fun k => lintegral_congr fun n => by
        have he : appendMarkedMomentum (boostedRestPair (P - nullVec k) n) k =
            markedTripleAtTotal P k n := by
          funext j
          fin_cases j <;> rfl
        rw [Function.comp_apply]
        unfold ψ
        rw [he])

private theorem integrate_left_test (A : CollisionData) (c : Constants)
    {C : ℝ} (hrow : ∀ P ∈ futureCone, ∀ u : Angle, ∀ i j : Axis,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          (originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j)^2)
        ∂phaseTwo) ≤ ENNReal.ofReal C)
    (i j : Axis) {F : Shell 2 → ℝ≥0∞} (hF : Measurable F)
    (hfin : ∀ p, F p ≠ ⊤) :
    (∫⁻ z, ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * F z.1
      ∂conservingMeasure 2 3) ≤
      (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal C) *
        ∫⁻ p, F p ∂pairSpectral := by
  let g := fun z : Shell 2 × Shell 3 =>
    ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * F z.1
  have hg : Measurable g := ((measurable_originalMark A c 2 i j).pow_const 2).ennreal_ofReal.mul
    (hF.comp measurable_fst)
  have hrestrict : (∫⁻ z, g z ∂conservingMeasure 2 3) =
      ∫⁻ z in pairTripleBranch, g z ∂conservingMeasure 2 3 := by
    rw [← lintegral_indicator isOpen_pairTripleBranch.measurableSet]
    apply lintegral_congr_ae
    filter_upwards [ae_originalMark_eq_zero_off_pairTripleBranch A c i j] with z hz
    by_cases hs : z ∈ pairTripleBranch
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      simp [g, hz hs]
  change (∫⁻ z, g z ∂conservingMeasure 2 3) ≤ _
  rw [hrestrict, lintegral_conservingMeasure_pairTriple_branch hg, lintegral_pairSpectral hF,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem isOpen_futureCone.measurableSet] with P hP
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  simp only [pairTripleFibreMap_apply, g]
  let f := F (boostedRestPair P u)
  have hf : f ≠ ⊤ := hfin _
  change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle, ENNReal.ofReal (legMeasure k) *
    (ENNReal.ofReal ((originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j)^2)
      * f) ∂phaseTwo) ≤ ENNReal.ofReal C * f
  have he (k : Space3) (n : Angle) :
      ENNReal.ofReal (legMeasure k) * (ENNReal.ofReal
        ((originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j)^2) * f) =
      f * ENNReal.ofReal (legMeasure k *
        (originalMark A c (boostedRestPair P u) (markedTripleAtTotal P k n) 2 i j)^2) := by
    rw [ENNReal.ofReal_mul (by unfold legMeasure; positivity)]
    ac_rfl
  simp_rw [he, lintegral_const_mul' f _ hf]
  rw [mul_comm (ENNReal.ofReal C)]
  exact mul_le_mul_of_nonneg_left (hrow P hP u i j) (by positivity)

/-- With the kernel squared, the incoming spectral marginal has a finite
uniform density bound. The bounded test formulation suffices for measuring sets. -/
theorem exists_originalMark_left_squared_spectral_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i j : Axis, ∀ F : Shell 2 → ℝ≥0∞, Measurable F →
      (∀ p, F p ≠ ⊤) →
      (∫⁻ z, ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * F z.1
        ∂conservingMeasure 2 3) ≤ C * ∫⁻ p, F p ∂pairSpectral := by
  obtain ⟨C, _, hC⟩ := exists_originalMark_square_row_bound A c hA
  refine ⟨ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal C, by finiteness, ?_⟩
  exact fun i j F hF hf => integrate_left_test A c hC i j hF hf

/-- The outgoing spectral marginal of the conserving marked chart is bounded
before multiplying by the reference kernel. -/
theorem originalMark_right_chart_spectral_bound {F : Shell 3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in pairTripleBranch, F z.2 ∂conservingMeasure 2 3) ≤
      (ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * phaseTwo univ) *
        ∫⁻ q, F q ∂tripleHardSpectral := by
  have hg : Measurable (fun z : Shell 2 × Shell 3 => F z.2) := hF.comp measurable_snd
  rw [lintegral_conservingMeasure_pairTriple_branch hg,
    lintegral_tripleHardSpectral hF, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [pairTripleFibreMap_apply, lintegral_const]
  simp_rw [← show ∀ P k n, (![boostedRestPair (P - nullVec k) n 0,
    boostedRestPair (P - nullVec k) n 1, k] : Shell 3) = markedTripleAtTotal P k n by
      intro P k n
      rfl]
  simp_rw [mul_comm _ (phaseTwo univ), ← lintegral_const_mul' (phaseTwo univ) _ (by finiteness)]
  have h := lintegral_mono_set (μ := (volume : Measure Four))
    (f := fun P => ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      phaseTwo univ * (ENNReal.ofReal (legMeasure k) *
        F ![boostedRestPair (P - nullVec k) n 0, boostedRestPair (P - nullVec k) n 1, k]) ∂phaseTwo)
    (subset_univ futureCone)
  simpa only [Measure.restrict_univ] using h

end QG.Scalar.Scattering
