import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateColumnBounds

/-! Absolute convergence and the exact inside-pair Fubini identity. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private modeMeasure from QG.Boson.Removal.Modes
open private responseCalibrationChi_mem responseCalibrationChi_measurable
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue
open private coordinateFubini from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateFubiniCore
open private coordinateWeightedColumn coordinateInputEnvelope coordinate_column_zero_output
  coordinate_columnBound_nonneg coordinate_weighted_bound coordinate_envelope_integrable
  coordinate_weighted_measurable coordinate_dividedLeg_modeIntegral
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateColumnBounds

private theorem coordinate_integrable_boundedSupport {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A : Set X} {K : X → ℂ} {C : ℝ}
    (hA : MeasurableSet A) (hFinite : μ A < ⊤) (hK : Measurable K)
    (hC : ∀ x, ‖K x‖ ≤ C) (hZero : ∀ x ∉ A, K x = 0) : Integrable K μ := by
  have hInd : A.indicator K = K := by
    funext x
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hZero x hx]
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hFinite⟩
  rw [← hInd, integrable_indicator_iff hA]
  exact Integrable.of_bound hK.aestronglyMeasurable C (ae_of_all _ hC)

private theorem coordinate_chi_integrable (t : ℝ) :
    Integrable (fun p : Space3 => (responseCalibrationChi t p : ℂ)) volume := by
  let A := responseCalibrationBand t
  have hA : MeasurableSet A := measurableSet_Ico.preimage measurable_norm
  have hSub : A ⊆ Metric.closedBall (0 : Space3) (2*t) :=
    fun _ h => mem_closedBall_zero_iff.mpr h.2.le
  apply coordinate_integrable_boundedSupport hA ((measure_mono hSub).trans_lt measure_closedBall_lt_top)
    (Complex.continuous_ofReal.measurable.comp (responseCalibrationChi_measurable t)) (C := 1)
  · intro p
    change ‖(responseCalibrationChi t p : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (responseCalibrationChi_mem t p).1]
    exact (responseCalibrationChi_mem t p).2
  · intro p hp
    have he : responseCalibrationChi t p = 0 := indicator_of_notMem hp _
    change (responseCalibrationChi t p : ℂ) = 0
    rw [he, Complex.ofReal_zero]

private theorem coordinate_pair_amp_cut (t : ℝ) (f g : Amp)
    (h : ∀ p ∉ responseCalibrationBand t, f p = 0) :
    pairAmp f g = ∫ p, ∑ a, (responseCalibrationChi t p : ℂ) * (conj (f p a) * g p a) := by
  apply integral_congr_ae
  exact ae_of_all _ fun p => Finset.sum_congr rfl fun a _ => by
    by_cases hp : p ∈ responseCalibrationBand t
    · have he : responseCalibrationChi t p = 1 := indicator_of_mem hp _
      simp [he]
    · simp [h p hp]

/-- The polarized inside pair is the absolutely convergent integral of the
two original weighted columns, with the outgoing input conjugated once. -/
theorem responseCalibration_coordinate_insidePair
    (c : Constants) {g : Space3 → ℝ} (hg : Measurable g)
    {r t : ℝ} (hr : r ≠ 0) (ht : 0 < t)
    (mark : Fin 2 → Option Bool) (b : Space3) (f : Fin 2 → Amp)
    (hf : ∀ i, Amplitude (f i)) :
    let Y (i : Fin 2) := coordinateWeightedColumn c g r t true (mark i) b (f i)
    let K (z : Fin 2 → (Space3 × Component)) := pairAmp (Y 0 (z 0)) (Y 1 (z 1))
    let ν := Measure.pi (fun _ : Fin 2 => modeMeasure)
    Integrable K ν ∧ (∫ z, K z ∂ν) =
      pairAmp (responseCalibrationDividedLeg c g t r (mark 0) true b (f 0))
        (responseCalibrationDividedLeg c g t r (mark 1) true b (f 1)) := by
  intro Y K ν
  let χ (p : Space3) : ℂ := responseCalibrationChi t p
  let F (a : Component) (i : Fin 2) (z : (Space3 × Component) × Space3) :=
    if i = 0 then conj (Y i z.1 z.2 a) else Y i z.1 z.2 a
  let G (i : Fin 2) := coordinateInputEnvelope c g r t (mark i) (f i)
  have hF (a : Component) (i : Fin 2) : AEStronglyMeasurable (F a i) (modeMeasure.prod volume) := by
    have h := coordinate_weighted_measurable c hg r t true (mark i) b (hf i) a
    by_cases hi : i = 0
    · simpa only [F, ite_eq_left hi] using Complex.continuous_conj.comp_aestronglyMeasurable h
    · simpa only [F, ite_eq_right hi] using h
  have hFG (a : Component) (i : Fin 2) (z : (Space3 × Component)) (p : Space3) : ‖F a i (z,p)‖ ≤ G i z := by
    have h := coordinate_weighted_bound c g hr ht true (mark i) b (f i) z p a
    by_cases hi : i = 0
    · simpa only [F, ite_eq_left hi, Complex.norm_conj] using h
    · simpa only [F, ite_eq_right hi] using h
  have hSwap (a : Component) := coordinateFubini χ (coordinate_chi_integrable t) (F a) (hF a) G
    (fun i => coordinate_envelope_integrable c g r t (mark i) (hf i)) (hFG a)
  let T (a : Component) (z : (Fin 2 → (Space3 × Component)) × Space3) := χ z.2 * ∏ i, F a i (z.1 i,z.2)
  let U (a : Component) (p : Space3) := χ p * ∏ i, ∫ z, F a i (z,p) ∂modeMeasure
  have hInt (a : Component) : Integrable (T a) (ν.prod volume) := (hSwap a).1
  have hIntU (a : Component) : Integrable (U a) volume := (hSwap a).2.1
  have hPin (z : Fin 2 → (Space3 × Component)) (p : Space3) (a : Component) :
      T a (z,p) = χ p * (conj (Y 0 (z 0) p a) * Y 1 (z 1) p a) := by
    simp [T, F, Fin.prod_univ_two]
  have hZero (i : Fin 2) (z : (Space3 × Component)) (p : Space3) (hp : p ∉ responseCalibrationBand t) :
      Y i z p = 0 := by
    funext a
    simp only [Y, coordinateWeightedColumn, Pi.smul_apply,
      coordinate_column_zero_output c g r t true (mark i) b z.2 a z.1 p hp,
      smul_zero, Pi.zero_apply]
  have hK : K =ᵐ[ν] fun z => ∑ a, ∫ p, T a (z,p) := by
    filter_upwards [ae_all_iff.mpr fun a => (hInt a).prod_right_ae] with z hz
    change pairAmp (Y 0 (z 0)) (Y 1 (z 1)) = _
    rw [coordinate_pair_amp_cut t _ _ (hZero 0 (z 0))]
    change (∫ p, ∑ a, χ p * (conj (Y 0 (z 0) p a) * Y 1 (z 1) p a)) = _
    simp_rw [← hPin]
    exact integral_finsetSum _ (fun a _ => hz a)
  let D (i : Fin 2) := responseCalibrationDividedLeg c g t r (mark i) true b (f i)
  have hRep (i : Fin 2) (p : Space3) (a : Component) :
      D i p a = ∫ z, Y i z p a ∂modeMeasure :=
    coordinate_dividedLeg_modeIntegral c hg hr ht true (mark i) b (hf i) p a
  have hD (p : Space3) (a : Component) :
      U a p = χ p * (conj (D 0 p a) * D 1 p a) := by
    simp [U, Fin.prod_univ_two, F, integral_conj, hRep]
  have hZeroD (p : Space3) (hp : p ∉ responseCalibrationBand t) : D 0 p = 0 := by
    funext a
    rw [hRep]
    simp [hZero 0 _ p hp]
  refine ⟨(integrable_finsetSum _ fun a _ => (hInt a).integral_prod_left).congr hK.symm, ?_⟩
  calc
    _ = ∑ a : Component, ∫ z, ∫ p, T a (z,p) ∂volume ∂ν := by
      rw [integral_congr_ae hK, integral_finsetSum _ (fun a _ => (hInt a).integral_prod_left)]
    _ = ∑ a : Component, ∫ p, U a p := Finset.sum_congr rfl fun a _ => (hSwap a).2.2
    _ = pairAmp (D 0) (D 1) := by
      rw [coordinate_pair_amp_cut t _ _ hZeroD, ← integral_finsetSum _ (fun a _ => hIntU a)]
      simp_rw [hD]
      rfl

end QG.Scalar.Fields
