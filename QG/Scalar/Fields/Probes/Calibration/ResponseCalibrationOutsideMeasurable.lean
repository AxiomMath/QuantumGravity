import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideMeasured

/-! Position measurability for the actual translated coefficient and removal form. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition Scattering
open private pairSlot fiveOutput fiveValue_eq_output from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS
open private countSpatial countSpatial_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countOuterRow countOuterRow_continuous from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier

private theorem outsideCubic_translate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (b : Space3) (f g h : Amp) :
    responseCalibrationCubicValue c j ρ μ s (responseCalibrationTranslate b f)
      (responseCalibrationTranslate b g) (responseCalibrationTranslate b h) =
    responseCalibrationCubicValue c j ρ μ s f g h := by
  unfold responseCalibrationCubicValue
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards with p
  have hadd (x y : ℝ) : cis (x+y) = cis x * cis y := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hPhase : cis ⟪b,p.1⟫_ℝ * cis ⟪b,p.2⟫_ℝ * cis ⟪b,-p.1-p.2⟫_ℝ = 1 := by
    rw [← hadd, ← hadd, inner_sub_right, inner_neg_right]
    rw [show ⟪b,p.1⟫_ℝ + ⟪b,p.2⟫_ℝ + (-⟪b,p.1⟫_ℝ - ⟪b,p.2⟫_ℝ) = 0 from by ring]
    simp [cis]
  simp only [spinTriple, responseCalibrationTranslate]
  linear_combination (responseCalibrationAnnularCubic c j ρ μ s (planeTriple p) a *
    f p.1 (a 0) * g p.2 (a 1) * h (-p.1-p.2) (a 2)) * hPhase

private theorem outsideFive_translate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ)
    (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool)
    (f : Fin 5 → Amp) :
    responseCalibrationFiveValue c j ρ μ g b r t s mark (fun i => responseCalibrationTranslate (-b) (f i)) =
      responseCalibrationFiveValue c j ρ μ g 0 r t s mark f := by
  rw [fiveValue_eq_output, fiveValue_eq_output]
  let Y (i : Fin 5) := responseCalibrationDividedLeg c g (responseCalibrationFiveScales t s i)
    r (mark i) (pairSlot i) b (responseCalibrationTranslate (-b) (f i))
  have hOut : fiveOutput c j ρ μ s (fun i => responseCalibrationTranslate b (Y i)) =
      fiveOutput c j ρ μ s Y := by
    simp only [fiveOutput, responseCalibration_translate_pair, outsideCubic_translate]
  change fiveOutput c j ρ μ s Y = _
  rw [← hOut]
  exact congrArg (fiveOutput c j ρ μ s) (funext fun i =>
    responseCalibration_dividedLeg_translate c g (responseCalibrationFiveScales t s i)
      r (mark i) (pairSlot i) b (f i))

private theorem outsideTail_translate (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ)
    (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (T : ∀ a, Finset (I a)) (a : ∀ i, I (responseCalibrationFiveScales t s i)) :
    responseCalibrationMeasuredFiveTail c j ρ μ g b r t s mark e T a =
      responseCalibrationMeasuredFiveTail c j ρ μ g 0 r t s mark e T a := by
  let f (i : Fin 5) := frameRep (e (responseCalibrationFiveScales t s i) (a i))
  let f₀ (i : Fin 5) := if a i ∈ T _ then f i else 0
  have he (z : Space3) : (fun i => if a i ∈ T _ then responseCalibrationTranslate z (f i) else 0) =
      fun i => responseCalibrationTranslate z (f₀ i) := by
    funext i
    by_cases hi : a i ∈ T (responseCalibrationFiveScales t s i)
    · simp [f₀, hi]
    · simp only [f₀, ite_eq_right hi]
      funext p d
      simp [responseCalibrationTranslate]
  have hb0 (z : Amp) : responseCalibrationTranslate 0 z = z := by
    funext k d
    simp [responseCalibrationTranslate, cis]
  unfold responseCalibrationMeasuredFiveTail
  change responseCalibrationFiveValue c j ρ μ g b r t s mark (fun i => responseCalibrationTranslate (-b) (f i)) -
    responseCalibrationFiveValue c j ρ μ g b r t s mark
      (fun i => if a i ∈ T _ then responseCalibrationTranslate (-b) (f i) else 0) = _
  rw [he, outsideFive_translate, outsideFive_translate]
  simp only [neg_zero, hb0]
  rfl

private theorem outsideAnnihilation_translate {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (n : ℕ) {f : Amp} (hf : Amplitude f)
    {v : Space3 → H.E} (hv : Continuous v) :
    Continuous fun b => relativeEntry_countAnnihilation S n
      (relativeEntry_countProbe_memLp (responseCalibration_translate_valid (-b) hf) 0) (v b) := by
  have hProbe (b : Space3) : relativeEntry_countProbe (responseCalibrationTranslate (-b) f) 0 =
      relativeEntry_countProbe f (-b) := by
    funext p
    have hconj (x : ℝ) : conj (cis x) = cis (-x) := by
      simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg, neg_mul, mul_neg]
    have hzero : cis 0 = 1 := by simp [cis]
    simp only [relativeEntry_countProbe, responseCalibrationTranslate, inner_zero_right, neg_zero,
      hzero, one_mul, map_mul, hconj, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm b]
  have hEq (b : Space3) : relativeEntry_countAnnihilation S n
      (relativeEntry_countProbe_memLp (responseCalibration_translate_valid (-b) hf) 0) (v b) =
      countSpatial S hbar (-b) (relativeEntry_countAnnihilation S n
        (relativeEntry_countProbe_memLp hf 0) (countSpatial S hbar b (v b))) := by
    have he (K K' : Modes 1 → ℂ) (hK : MemLp K 2 (dm 1)) (hK' : MemLp K' 2 (dm 1))
        (h : K = K') : relativeEntry_countAnnihilation S n hK = relativeEntry_countAnnihilation S n hK' := by
      subst K'
      rfl
    rw [he _ _ _ (relativeEntry_countProbe_memLp hf (-b)) (hProbe b),
      relativeEntry_countAnnihilation_spatial S hh n hf (v b), neg_neg]
  simp_rw [hEq]
  exact countUnitary_continuous_apply (fun w => (countSpatial_continuous S hbar w).comp continuous_neg)
    ((relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0)).continuous.comp
      (countUnitary_continuous_apply (countSpatial_continuous S hbar) hv))

private theorem outsideIndexedRemoval_continuous {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) {J : Type*} {I : J → Type*}
    (f : ∀ j, I j → Amp) (hf : ∀ j i, Amplitude (f j i))
    (m : ℕ) (r : ℝ) (A : List (Σ j, I j)) {v : Space3 → H.E} (hv : Continuous v) :
    Continuous fun b => (responseCalibrationIndexedCreateWord S
      (fun j i => responseCalibrationTranslate (-b) (f j i))
      (fun j i => responseCalibration_translate_valid (-b) (hf j i)) m r A).adjoint (v b) := by
  induction A generalizing v with
  | nil => exact (countNumberSector S m).adjoint.continuous.comp hv
  | cons a as ih =>
    simp only [responseCalibrationIndexedCreateWord, ContinuousLinearMap.adjoint_comp,
      map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_apply, smul_apply]
    simpa only [Pi.smul_apply, map_smul, RingHom.id_apply] using
      ih ((outsideAnnihilation_translate S hh (m + as.length) (hf a.1 a.2) hv).const_smul ((r⁻¹ : ℝ) : ℂ))

/-- The remainder paired with continuous endpoints is measurable for countable annular mode
lists. The plane phase cancels exactly in the coefficients, while translated removal words
are strongly continuous. -/
theorem responseCalibration_measuredFiveFormTail_measurable (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (g : Space3 → ℝ) (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} [∀ a, Countable (I a)] (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (T : ∀ a, Finset (I a)) {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    {H : Hilbert} (S : Sectors H) (m : ℕ) {U V : Space3 → H.E} (hU : Continuous U) (hV : Continuous V) :
    Measurable fun b => responseCalibrationMeasuredFiveFormTail c j ρ μ g b r t s mark e T ω S m (U b) (V b) := by
  let J := ResponseCalibrationFiveAnnuli t s
  let E := responseCalibrationFiveSlotEquiv (t := t) (s := s) (I := I) ω
  let P (i : Fin k) := responseCalibrationFiveAnnulus t s (ω (.inr i))
  let Q (i : Fin l) := responseCalibrationFiveAnnulus t s (ω (.inl i))
  let f (a : J) (i : I a.val) := frameRep (e a.val i)
  have hf (a : J) (i : I a.val) : Amplitude (f a i) := QG.Scalar.Laboratory.faceOneBodyBand_valid (e a.val i)
  let W := (∀ i, I (Q i).val) × (∀ i, I (P i).val)
  unfold responseCalibrationMeasuredFiveFormTail
  refine Measurable.tsum (ι := W) fun w => ?_
  unfold responseCalibrationIndexedWickTerm
  simp only [outsideTail_translate c j ρ μ g _ r t s mark e T]
  exact measurable_const.mul
    ((outsideIndexedRemoval_continuous S c.quantum.ne' f hf m r
        (List.ofFn fun i => ⟨Q i, w.1 i⟩) hV).inner
      (outsideIndexedRemoval_continuous S c.quantum.ne' f hf m r
        (List.ofFn fun i => ⟨P i, w.2 i⟩) hU)).measurable

/-- Continuity of the physical outside row on the original Hilbert space. -/
theorem responseCalibration_outsideRow_continuous {H : Hilbert} (S : Sectors H) (n : ℕ)
    {hbar s r : ℝ} (hh : 0 < hbar) (hs : 0 < s) (hr : 0 ≤ r)
    {A : Set Space3} (hA : MeasurableSet A) (v : H.E) (a : Spins 1) :
    Continuous (responseCalibrationOutsideRow S n hh.le hs hr hA v a) :=
  continuous_const.smul ((countOuterRow_continuous S hh.ne' n
    (responseCalibration_outsideProbe_amplitude hh.le hs hr hA (a 0)) v).comp continuous_neg)

end QG.Scalar.Fields
