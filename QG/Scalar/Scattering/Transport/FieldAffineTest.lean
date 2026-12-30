import QG.Scalar.Scattering.Transport.FieldAffinePair
import QG.Scalar.Scattering.Transport.FieldCutTest
import QG.Scalar.Scattering.Transport.FieldFiniteFibre

/-! Tests supported in a shell region represented by a weighted affine chart. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel

set_option autoImplicit false

/-- A bounded sequence supported in the pushforward region tests cut phases if
its chart pullbacks lie in a fixed finite-dimensional space on almost every fibre. -/
theorem FieldCutTest.of_affine {X : Type*} [MeasurableSpace X] {k g : ℕ}
    (μ : Measure X) [SigmaFinite μ]
    (q : X × ℝ → Shell k) (hq : Measurable q) (Ω : Set (X × ℝ)) (hΩ : MeasurableSet Ω)
    (hChart : ((μ.prod volume).restrict Ω).map q ≪ volume)
    (c : Constants) (B : Finset (Fin k)) (hB : 3 ≤ B.card)
    (hRadial : FieldRadialChart q Ω B)
    (w : X × ℝ → ℂ) (hw : Measurable w) (hSupport : ∀ z ∉ Ω, w z = 0)
    (D : Set (Shell k)) (hD : MeasurableSet D)
    (hMap : ((μ.prod volume).withDensity (fun z => ENNReal.ofReal (‖w z‖ ^ 2))).map q =
      volume.restrict D)
    (v : ℕ → Shell k → ℂ) (hv : ∀ j, MemLp (v j) 2 volume)
    (hBound : ∃ C : ℝ, ∀ j, (∫ y, ‖v j y‖ ^ 2) ≤ C)
    (hOutside : ∀ j, ∀ᵐ y ∂volume, y ∉ D → v j y = 0)
    (hFinite : ∀ᵐ x ∂μ, ∃ V : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)),
      FiniteDimensional ℂ V ∧ ∀ j, ∃ b ∈ V, ∀ᵐ r ∂volume, b r = w (x,r) * v j (q (x,r))) :
    FieldCutTest c g v := by
  refine ⟨hv, ?_⟩
  intro u hu huL t ht s
  let σ := μ.prod (volume : Measure ℝ)
  let ρ (p : X × ℝ) : ℝ≥0 := (‖w p‖ ^ 2).toNNReal
  have hρ : Measurable ρ := (hw.norm.pow_const 2).real_toNNReal
  have hρReal (p : X × ℝ) : (ρ p : ℝ) = ‖w p‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hPush : (σ.withDensity (fun p => (ρ p : ℝ≥0∞))).map q = volume.restrict D := hMap
  have hLe : (σ.withDensity (fun p => ENNReal.ofReal (‖w p‖ ^ 2))).map q ≤ volume :=
    hMap.le.trans restrict_le_self
  have hQ : QuasiMeasurePreserving q (σ.withDensity (fun p => (ρ p : ℝ≥0∞))) volume :=
    ⟨hq, absolutelyContinuous_of_le hLe⟩
  have hIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Shell k → E) (hF : AEStronglyMeasurable F volume) :
      (∫ y in D, F y) = ∫ p, (‖w p‖ ^ 2) • F (q p) ∂σ := by
    have hFMap : AEStronglyMeasurable F ((σ.withDensity (fun p => (ρ p : ℝ≥0∞))).map q) := by
      rw [hPush]
      exact hF.mono_measure restrict_le_self
    rw [← hPush, integral_map hq.aemeasurable hFMap, integral_withDensity_eq_integral_smul hρ]
    apply integral_congr_ae
    exact Eventually.of_forall fun p => by
      change (ρ p : ℝ) • F (q p) = (‖w p‖ ^ 2) • F (q p)
      rw [hρReal]
  let U (j : ℕ) (p : X × ℝ) := w p * u (t j) (q p) s
  let W (j : ℕ) (p : X × ℝ) := w p * v j (q p)
  have hU (j : ℕ) : MemLp (U j) 2 σ := fieldWeightedPullback_memLp hq hw hLe (huL (t j) s)
  have hW (j : ℕ) : MemLp (W j) 2 σ := fieldWeightedPullback_memLp hq hw hLe (hv j)
  obtain ⟨d, hd, hMajor⟩ := hu.majorant s
  let d' (p : X × ℝ) : ℝ := ‖w p * (d (q p) : ℂ)‖
  have hd' : MemLp d' 2 σ := (fieldWeightedPullback_memLp hq hw hLe hd.ofReal).norm
  have hDom (j : ℕ) : ∀ᵐ p ∂σ, ‖U j p‖ ≤ d' p := by
    filter_upwards [(ae_withDensity_iff hρ.coe_nnreal_ennreal).mp (hQ.ae (hMajor (t j)))] with p hp
    by_cases hpZero : w p = 0
    · simp only [U, d', hpZero, zero_mul, le_refl]
    · have hpWeight : (ρ p : ℝ≥0∞) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hpZero))).ne'
      change ‖w p * u (t j) (q p) s‖ ≤ ‖w p * (d (q p) : ℂ)‖
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left ((hp hpWeight).trans (le_abs_self _)) (norm_nonneg (w p))
  have hChartBound : ∃ C : ℝ, ∀ j, (∫ p, ‖W j p‖ ^ 2 ∂σ) ≤ C := by
    obtain ⟨C, hC⟩ := hBound
    refine ⟨C, fun j => ?_⟩
    have hMass : Integrable (fun y => ‖v j y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
    calc
      (∫ p, ‖W j p‖ ^ 2 ∂σ) = ∫ y in D, ‖v j y‖ ^ 2 := by
        simpa only [W, norm_mul, mul_pow, smul_eq_mul] using
          (hIntegral (fun y => ‖v j y‖ ^ 2) hMass.aestronglyMeasurable).symm
      _ = ∫ y, ‖v j y‖ ^ 2 := by
        rw [← integral_indicator hD]
        apply integral_congr_ae
        filter_upwards [hOutside j] with y hy
        by_cases hyD : y ∈ D
        · exact indicator_of_mem hyD _
        · simp only [indicator_of_notMem hyD, hy hyD, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ ≤ C := hC j
  have hWeak : ∀ᵐ x ∂μ, ∀ a : ℝ → ℂ, MemLp a 2 volume →
      Tendsto (fun j => ∫ r, conj (a r) * U j (x,r)) atTop (𝓝 0) :=
    (fieldCutPhase_affinePairing_tendsto μ q hq Ω hΩ hChart c B hB hRadial
      w hw hLe hSupport hu ht).mono fun _ hx a ha => hx a ha s
  have hLimit := fieldFiniteFibre_pair_tendsto U W hU hW ⟨d', hd', hDom⟩ hChartBound hWeak hFinite
  refine hLimit.congr fun j => ?_
  let F (y : Shell k) := conj (v j y) * u (t j) y s
  have hF : AEStronglyMeasurable F volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable (hv j).aestronglyMeasurable).mul
      (huL (t j) s).aestronglyMeasurable
  change (∫ p, conj (W j p) * U j p ∂σ) = ∫ y, F y
  calc
    (∫ p, conj (W j p) * U j p ∂σ) = ∫ p, (‖w p‖ ^ 2) • F (q p) ∂σ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        simp only [W, U, F, map_mul, Complex.real_smul, Complex.ofReal_pow]
        rw [← Complex.conj_mul']
        ac_rfl
    _ = ∫ y in D, F y := (hIntegral F hF).symm
    _ = ∫ y, F y := by
      rw [← integral_indicator hD]
      apply integral_congr_ae
      filter_upwards [hOutside j] with y hy
      by_cases hyD : y ∈ D
      · exact indicator_of_mem hyD F
      · simp only [indicator_of_notMem hyD, F, hy hyD, map_zero, zero_mul]

end QG.Scalar.Scattering
