import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPotentials
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The literal outgoing white-mode representative and its real spatial potentials. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped Classical ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Recognition
open QG.ScalarModel.BH (mode angularFiber)

namespace QG.Scalar.Evaporation.TerminalModePotentials

open TerminalCompactLabels TerminalContractedPhase TerminalContractedPotentials
open TerminalContractedShell TerminalContractedShellMembership TerminalCottonInverse
open TerminalOuterLocalization TerminalRadialWindow TerminalShellAmplitude TerminalShellCut

open private scalarRotation signedRadialCoefficient_integrable translatedTriple_apply
  translatedTriple_smooth from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedPhase
open private conj_cis_eq from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow

set_option maxHeartbeats 650000

/-- The signed distance integral after taking the common Cartesian symbol
outside the integral. -/
def distanceSpectrum (s : Set ℝ) (m : ModeIndex) (imaginary reflected : Bool)
    (a : ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ d in s, conj (signedRadialCoefficient m imaginary reflected (a d)) *
    conj (signedRadialPhase reflected r d)

private theorem distanceSpectrum_eq_fourier {s : Set ℝ} (hs : MeasurableSet s)
    (m : ModeIndex) (imaginary reflected : Bool) (a : ℝ → ℂ) (r : ℝ) :
    distanceSpectrum s m imaginary reflected a r =
      𝓕 (s.indicator (fun d => conj (signedRadialCoefficient m imaginary reflected (a d))))
        ((if reflected then r else -r) / (2 * Real.pi)) := by
  rw [distanceSpectrum, Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hs]
  apply integral_congr_ae
  refine ae_of_all _ fun d => ?_
  by_cases hd : d ∈ s
  · simp only [indicator_of_mem hd, smul_eq_mul, signedRadialPhase]
    rw [conj_cis_eq]
    simp only [cis]
    rw [mul_comm]
    have harg : -(if reflected then r * d else -r * d) =
        -2 * Real.pi * d * ((if reflected then r else -r) / (2 * Real.pi)) := by
      cases reflected <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        field_simp [Real.pi_ne_zero]
    rw [harg, mul_comm Complex.I]
  · simp [hd]

private theorem distanceSpectrum_contDiff {s : Set ℝ} (hs : MeasurableSet s)
    {D : ℝ} (hsD : s ⊆ closedBall (0 : ℝ) D) (m : ModeIndex)
    (imaginary reflected : Bool) {a : ℝ → ℂ} (ha : IntegrableOn a s) :
    ContDiff ℝ ∞ (distanceSpectrum s m imaginary reflected a) := by
  let f : ℝ → ℂ := fun d => conj (signedRadialCoefficient m imaginary reflected (a d))
  have hInt : IntegrableOn f s := signedRadialCoefficient_integrable m imaginary reflected ha
  have hMom (n : ℕ) : Integrable (fun d => ‖d‖ ^ n * ‖s.indicator f d‖) := by
    have hMomOn : IntegrableOn (fun d => ‖d‖ ^ n * ‖f d‖) s := by
      refine (hInt.norm.const_mul (D ^ n)).mono'
        ((continuous_norm.pow n).aestronglyMeasurable.mul hInt.norm.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (μ := volume) hs] with d hd
      have hnorm : ‖d‖ ≤ D := by simpa only [mem_closedBall, dist_zero_right] using hsD hd
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (norm_nonneg _)
    have hEq : (fun d => ‖d‖ ^ n * ‖s.indicator f d‖) =
        s.indicator (fun d => ‖d‖ ^ n * ‖f d‖) := by
      funext d
      by_cases hd : d ∈ s <;> simp [hd]
    rw [hEq, integrable_indicator_iff hs]
    exact hMomOn
  have hF : ContDiff ℝ ∞ (𝓕 (s.indicator f)) := Real.contDiff_fourier (fun n _ => hMom n)
  rw [show distanceSpectrum s m imaginary reflected a =
      fun r => 𝓕 (s.indicator f) ((if reflected then r else -r) / (2 * Real.pi)) from
    funext (distanceSpectrum_eq_fourier hs m imaginary reflected a)]
  apply hF.comp
  cases reflected <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

private theorem retainedFactor_measurable (T : Taper) (H : Harmonics) (m : ModeIndex)
    (a : Component) : Measurable (fun k => retainedFactor T H m k a) := by
  have hA : Measurable (fun n => angularFiber H m n a) :=
    measurable_of_continuousOn_compl_singleton 0 (angularFiber_continuousOn H m a)
  have hn : Measurable (fun k : Space3 => ‖k‖⁻¹ • k) := measurable_norm.inv.smul measurable_id
  have ht : Measurable (fun k : Space3 => T.χ ‖k‖) := T.continuous.measurable.comp measurable_norm
  unfold retainedFactor
  exact (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hA.comp hn))).div
    (Complex.continuous_ofReal.measurable.comp measurable_norm)).mul
    (Complex.continuous_ofReal.measurable.comp ht)).div_const _

theorem contractedModeSymbol_measurable {c : Constants} (A : Shear c) (T : Taper)
    (H : Harmonics) (m : ModeIndex) (i : SpinPair) :
    Measurable (contractedModeSymbol A T H m i) := by
  have hK : Measurable (fun q : Plane => planeTriple (-q.1, q.1 - q.2)) :=
    translatedTriple_smooth.continuous.measurable
  have hterm (b : Spins 3) : Measurable (fun q : Plane =>
      if (b 1, b 2) = i then
        A.K (planeTriple (-q.1, q.1 - q.2)) b * retainedFactor T H m (-q.1) (b 0) else 0) := by
    by_cases hb : (b 1, b 2) = i
    · simp only [hb, ite_true]
      exact ((A.measurable b).comp hK).mul
        ((retainedFactor_measurable T H m (b 0)).comp measurable_fst.neg)
    · simp [hb]
  unfold contractedModeSymbol
  exact Complex.continuous_conj.measurable.comp
    (Finset.measurable_sum _ fun b _ => hterm b)

private theorem angularFiber_contDiffAt (H : Harmonics) (m : ModeIndex) (a : Component)
    {n : Space3} (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (fun k => angularFiber H m k a) n := by
  have hD (i j : Axis) :
      ContDiff ℝ ∞ (fun k => partialD (partialD (H.atMode m) i) j k) := by
    apply contDiff_infty.mpr
    intro N
    exact QG.Geometry.partialD_smooth
      (QG.Geometry.partialD_smooth (H.smooth m.degree m.component (N + 2)) i) j
  have hP (i j : Axis) : ContDiffAt ℝ ∞ (fun k : Space3 => Project k i j) n := by
    have hNorm : ContDiffAt ℝ ∞ (fun k : Space3 => ‖k‖) n := contDiffAt_norm ℝ hn
    have hCoord (i : Axis) : ContDiffAt ℝ ∞ (fun k : Space3 => k i) n :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
    unfold Project
    simp only [Matrix.of_apply]
    exact contDiffAt_const.sub (((hCoord i).mul (hCoord j)).div (hNorm.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)))
  have hT (i j : Axis) : ContDiffAt ℝ ∞ (fun k => sphereHess (H.atMode m) k i j) n := by
    have hD' (i j : Axis) :
        ContDiffAt ℝ ∞ (fun k => partialD (partialD (H.atMode m) i) j k) n :=
      (hD i j).contDiffAt
    unfold sphereHess TTproject
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    fun_prop
  have hX (i j : Axis) : ContDiffAt ℝ ∞ (fun k => crossMatrix k i j) n := by
    fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;> fun_prop
  have hTensor (i j : Axis) : ContDiffAt ℝ ∞ (fun k => tensorHarmonic H m k i j) n := by
    by_cases hm : m.type = .polar
    · simp only [tensorHarmonic, hm, ite_true, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [tensorHarmonic, hm, ite_false, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.mul_apply, smul_eq_mul]
      fun_prop
  by_cases hm : m.type = .scalar <;> cases a <;> simp only [angularFiber, hm, ite_true,
    ite_false, Sum.elim_inl, Sum.elim_inr]
  · exact contDiffAt_const
  · exact (contDiff_infty.mpr (H.smooth m.degree m.component)).contDiffAt
  · exact hTensor _ _
  · exact contDiffAt_const

private theorem retainedFactor_contDiffAt (T : Taper) (hT : ContDiff ℝ ∞ T.χ)
    (H : Harmonics) (m : ModeIndex) (a : Component) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fun l => retainedFactor T H m l a) k := by
  have hN : ContDiffAt ℝ ∞ (fun l : Space3 => ‖l‖) k := contDiffAt_norm ℝ hk
  have hn := norm_ne_zero_iff.mpr hk
  have hDir : ContDiffAt ℝ ∞ (fun l : Space3 => ‖l‖⁻¹ • l) k :=
    (hN.inv hn).smul contDiffAt_id
  have hDirNe : ‖k‖⁻¹ • k ≠ 0 := smul_ne_zero (inv_ne_zero hn) hk
  have hLocal : ContDiffAt ℝ ∞ (fun l : Space3 => angularFiber H m l a) (‖k‖⁻¹ • k) :=
    angularFiber_contDiffAt H m a hDirNe
  have hAngular : ContDiffAt ℝ ∞ (fun l : Space3 => angularFiber H m (‖l‖⁻¹ • l) a) k :=
    ContDiffAt.comp (f := fun l : Space3 => ‖l‖⁻¹ • l) k hLocal hDir
  have hA : ContDiffAt ℝ ∞ (fun l : Space3 => (angularFiber H m (‖l‖⁻¹ • l) a : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k hAngular
  have hT' : ContDiffAt ℝ ∞ (fun l : Space3 => (T.χ ‖l‖ : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k (hT.contDiffAt.comp k hN)
  have hNorm : ContDiffAt ℝ ∞ (fun l : Space3 => (‖l‖ : ℂ)) k :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp k hN
  have hRotation : ContDiffAt ℝ ∞ (fun _ : Space3 => scalarRotation a) k := contDiffAt_const
  unfold retainedFactor
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    (((hRotation.mul hA).mul (hNorm.inv (Complex.ofReal_ne_zero.mpr hn))).mul hT').div_const
      (Real.sqrt (2 * Real.pi) : ℂ)

/-- A smooth taper and the raw shear components on the nonzero-leg
chart supply the full angular mode's Cartesian smoothness. -/
theorem contractedModeSymbol_contDiffAt {c : Constants} (A : Shear c) (T : Taper)
    (hT : ContDiff ℝ ∞ T.χ) (H : Harmonics) (m : ModeIndex) (i : SpinPair)
    (p k : Space3) (hk : k ≠ 0)
    (hRaw : ∀ b, ContDiffAt ℝ ∞ (fun l : Space3 => A.K (translatedTriple (l, p)) b) k) :
    ContDiffAt ℝ ∞ (fun l : Space3 => contractedModeSymbol A T H m i (l, p)) k := by
  have hNeg : ContDiffAt ℝ ∞ (fun l : Space3 => -l) k := contDiffAt_id.neg
  have ht (b : Spins 3) : ContDiffAt ℝ ∞ (fun l : Space3 =>
      if (b 1, b 2) = i then
        A.K (translatedTriple (l, p)) b * retainedFactor T H m (-l) (b 0) else 0) k := by
    by_cases hb : (b 1, b 2) = i
    · simp only [hb, ite_true]
      exact (hRaw b).mul ((retainedFactor_contDiffAt T hT H m (b 0) (neg_ne_zero.mpr hk)).comp k hNeg)
    · simpa only [hb, ite_false] using (contDiffAt_const (c := (0 : ℂ)) (𝕜 := ℝ) (n := ∞) (x := k))
  exact RCLike.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k
    (ContDiffAt.sum fun b _ => ht b)

/-- The retained mode with its exact two signed distance factors and
the Cartesian shear symbol at the translated momentum. -/
def outgoingModeRepresentative {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool)
    (i : SpinPair) (q : Plane) : ℂ :=
  contractedModeSymbol A T H m i (q.1 + q.2, q.2) *
    (distanceSpectrum s m imaginary false a ‖q.1 + q.2‖ +
      distanceSpectrum s m imaginary true a ‖q.1 + q.2‖)

theorem outgoingModeRepresentative_ae_eq {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (v : Radial) (a : ℝ → ℂ)
    (imaginary : Bool)
    (hEval : (⇑v : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s a) (i : SpinPair) :
    contractedMomentum A (TerminalRealFrame.whiteRow (mode H m v) imaginary) i
      =ᵐ[volume] outgoingModeRepresentative A T s H m a imaginary i := by
  filter_upwards [contractedMomentum_whiteMode_phase A T s H m v a imaginary i hEval] with q hq
  rw [hq, outgoingModeRepresentative, mul_add]
  congr 1 <;>
    (rw [distanceSpectrum, ← integral_const_mul]; apply integral_congr_ae;
     exact ae_of_all _ fun d => by unfold contractedModeTerm; ring)

theorem outgoingModeRepresentative_measurable {c : Constants} (A : Shear c) (T : Taper)
    {s : Set ℝ} (hs : MeasurableSet s) {D : ℝ}
    (hsD : s ⊆ closedBall (0 : ℝ) D) (H : Harmonics) (m : ModeIndex)
    {a : ℝ → ℂ} (ha : IntegrableOn a s) (imaginary : Bool) (i : SpinPair) :
    Measurable (outgoingModeRepresentative A T s H m a imaginary i) := by
  have hsum : Measurable (fun q : Plane => q.1 + q.2) := measurable_fst.add measurable_snd
  have hrad (b : Bool) : Measurable (fun q : Plane =>
      distanceSpectrum s m imaginary b a ‖q.1 + q.2‖) :=
    (distanceSpectrum_contDiff hs hsD m imaginary b ha).continuous.measurable.comp hsum.norm
  exact ((contractedModeSymbol_measurable A T H m i).comp
    (hsum.prodMk measurable_snd)).mul ((hrad false).add (hrad true))

/-- The distance factors preserve the literal dyadic band on all three legs,
including the spectator. -/
theorem outgoingModeRepresentative_support_band {c : Constants} (A : Shear c) (T : Taper)
    (s : Set ℝ) (H : Harmonics) (m : ModeIndex) (a : ℝ → ℂ) (imaginary : Bool)
    (S : Shell 3 → Spins 3 → ℂ)
    (hK : A.K = WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut S))
    {t : ℝ} (ht : 0 < t) (hT : tsupport T.χ ⊆ Ici t)
    (i : SpinPair) (p : Space3) (leg : Fin 3) :
    tsupport (fun k : Space3 => outgoingModeRepresentative A T s H m a imaginary i (k, p)) ⊆
      {k | ‖translatedTriple (k + p, p) leg‖ ∈
        Icc (t / (2 * Real.sqrt (Real.log (2 + 2 / t)))) 2} := by
  let B : Space3 → ℂ := fun k => contractedModeSymbol A T H m i (k, p)
  let F : Space3 → ℂ := fun k => outgoingModeRepresentative A T s H m a imaginary i (k, p)
  have hSupports : tsupport F ⊆ (fun k => k + p) ⁻¹' tsupport B := by
    apply closure_minimal _ (isClosed_closure.preimage (continuous_id.add continuous_const))
    intro k hk
    apply subset_tsupport B
    by_contra hz
    apply (Function.mem_support.mp hk)
    have hz' : B (k + p) = 0 := Function.notMem_support.mp hz
    change B (k + p) * _ = 0
    rw [hz', zero_mul]
  exact fun k hk => contractedModeSymbol_support_band A T H m i p S hK ht hT leg (hSupports hk)

theorem outgoingModeRepresentative_band {c : Constants} (A : Shear c) (T : Taper)
    {s : Set ℝ} (hs : MeasurableSet s) {D : ℝ}
    (hsD : s ⊆ closedBall (0 : ℝ) D) (H : Harmonics) (m : ModeIndex)
    {a : ℝ → ℂ} (ha : IntegrableOn a s) (imaginary : Bool)
    (S : Shell 3 → Spins 3 → ℂ)
    (hK : A.K = WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut S))
    {t : ℝ} (ht : 0 < t) (hT : tsupport T.χ ⊆ Ici t)
    (hSmooth : ∀ i p k, (∀ j, translatedTriple (k, p) j ≠ 0) →
      ContDiffAt ℝ ∞ (fun l : Space3 => contractedModeSymbol A T H m i (l, p)) k)
    (p : Space3) (j : Component) :
    CompactBand (column (outgoingModeRepresentative A T s H m a imaginary) p j) := by
  intro i
  let F : Space3 → ℂ := fun k => outgoingModeRepresentative A T s H m a imaginary (i, j) (k, p)
  let L := t / (2 * Real.sqrt (Real.log (2 + 2 / t)))
  have hL : 0 < L := by
    have hlog : 0 < Real.log (2 + 2 / t) :=
      Real.log_pos (by linarith [div_pos (show (0 : ℝ) < 2 by norm_num) ht])
    dsimp [L]
    positivity
  have hLeg (k : Space3) (hk : k ∈ tsupport F) (l : Fin 3) :
      ‖translatedTriple (k + p, p) l‖ ∈ Icc L 2 :=
    outgoingModeRepresentative_support_band A T s H m a imaginary S hK ht hT (i, j) p l hk
  have hkBound (k : Space3) (hk : k ∈ tsupport F) : ‖k‖ ∈ Icc L 2 := by
    simpa only [translatedTriple_apply, Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_right] using
      hLeg k hk 1
  have hSmoothF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro k
    by_cases hk : k ∈ tsupport F
    · have hLegNe (l : Fin 3) : translatedTriple (k + p, p) l ≠ 0 :=
        norm_pos_iff.mp (hL.trans_le (hLeg k hk l).1)
      have hk0 : k + p ≠ 0 := by
        simpa only [translatedTriple_apply, Matrix.cons_val_zero, neg_ne_zero] using hLegNe 0
      have hAdd : ContDiffAt ℝ ∞ (fun l : Space3 => l + p) k := by fun_prop
      have hN : ContDiffAt ℝ ∞ (fun l : Space3 => ‖l + p‖) k :=
        (contDiffAt_norm ℝ hk0).comp k hAdd
      have hD' (b : Bool) : ContDiffAt ℝ ∞ (fun l : Space3 =>
          distanceSpectrum s m imaginary b a ‖l + p‖) k :=
        (distanceSpectrum_contDiff hs hsD m imaginary b ha).contDiffAt.comp k hN
      exact ((hSmooth (i, j) p (k + p) hLegNe).comp k hAdd).mul ((hD' false).add (hD' true))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hk] with l hl
      exact image_eq_zero_of_notMem_tsupport hl
  refine ⟨hSmoothF, (isCompact_closedBall (0 : Space3) 2).of_isClosed_subset isClosed_closure
    (fun k hk => by simpa only [mem_closedBall, dist_zero_right] using (hkBound k hk).2), ?_⟩
  intro hk
  exact hL.not_ge (by simpa only [norm_zero] using (hkBound 0 hk).1)

private theorem cartesianCoordinate_measurable (a : Axis) :
    Measurable (fun q : Plane => (q.1 a : ℂ)) :=
  (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_fst)).measurable

private theorem crossColumn_measurable {X : Type*} [MeasurableSpace X]
    (v : X → Axis → ℂ) (S : X → Axis → Axis → ℂ)
    (hv : ∀ i, Measurable (fun x => v x i)) (hS : ∀ i j, Measurable (fun x => S x i j))
    (i j : Axis) : Measurable (fun x => crossColumn (v x) (S x) i j) := by
  fin_cases i
  · exact ((hv 1).mul (hS 2 j)).sub ((hv 2).mul (hS 1 j))
  · exact ((hv 2).mul (hS 0 j)).sub ((hv 0).mul (hS 2 j))
  · exact ((hv 0).mul (hS 1 j)).sub ((hv 1).mul (hS 0 j))

private theorem preCottonSpectrum_measurable (h : ℝ) (F : SpinPair → Plane → ℂ)
    (hF : ∀ i, Measurable (F i)) (j a : Component) :
    Measurable (fun q : Plane => preCottonSpectrum h (column (screenFirst F) q.2 j) q.1 a) := by
  let v : Plane → Fibre := fun q b => inverseWhiteFactor h b q.1 * screenFirst F (b, j) q
  have hWeight (b : Bool) : Measurable (fun q : Plane => (slotWeight h b q.1 : ℂ)) := by
    apply Complex.continuous_ofReal.measurable.comp
    cases b <;> simp only [slotWeight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have hv (b : Component) : Measurable (fun q => v q b) := by
    have hw : Measurable (fun q : Plane => inverseWhiteFactor h b q.1) := by
      by_cases hb : b = sc
      · simpa only [inverseWhiteFactor, hb, ite_true] using hWeight true
      · simpa only [inverseWhiteFactor, hb, ite_false] using hWeight false
    exact hw.mul (screenFirst_measurable hF (b, j))
  change Measurable (fun q : Plane => inverseCotton q.1 (v q) a)
  rcases a with ⟨i, l⟩ | a
  · change Measurable (fun q : Plane =>
      (Complex.I / (‖q.1‖ ^ 4 : ℝ)) *
        crossColumn (fun b => (q.1 b : ℂ)) (fun b d => v q (tt b d)) i l)
    have hNorm : Measurable (fun q : Plane => (‖q.1‖ ^ 4 : ℝ)) := measurable_fst.norm.pow_const _
    exact (measurable_const.div (Complex.continuous_ofReal.measurable.comp hNorm)).mul
      (crossColumn_measurable _ _ cartesianCoordinate_measurable (fun b d => hv (tt b d)) i l)
  · exact hv sc

private theorem transformSchwartz_measurable (f : Space3 → Test)
    (hf : Measurable (fun q : Plane => f q.2 q.1)) :
    Measurable (fun q : Plane => transformSchwartz (f q.2) q.1) := by
  have hPhase : Continuous (fun q : Plane × Space3 =>
      Complex.exp (-Complex.I * ↑⟪q.1.1, q.2⟫_ℝ)) := by fun_prop
  have h : Measurable (fun q : Plane × Space3 =>
      Complex.exp (-Complex.I * ↑⟪q.1.1, q.2⟫_ℝ) * (f q.1.2 q.2 : ℂ)) :=
    hPhase.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  simp_rw [transformSchwartz_apply, transform]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Space3))).measurable.const_mul _

private theorem omittedTest_family_measurable {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (f : Space3 → Test) (hf : Measurable (fun q : Plane => f q.2 q.1)) :
    Measurable (fun q : Plane => omittedTest C R hC (f q.2) q.1) := by
  simp_rw [omittedTest_apply hC hR, omittedWave]
  exact (measurable_const.sub ((shellCut_smooth C R).continuous.measurable.comp measurable_fst)).smul hf

private theorem whiteOmittedSpectrum_measurable (c : Constants) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 1 ≤ R) (u : Space3 → CauchyTests)
    (hs : Measurable (fun q : Plane => (u q.2).scalar q.1))
    (ht : ∀ i j, Measurable (fun q : Plane => (u q.2).potential i j q.1))
    (b : Component) :
    Measurable (fun q : Plane => whiteTestSpectrum c.hbar ((u q.2).omitted (R := R) hC) q.1 b) := by
  have hS := transformSchwartz_measurable (fun p => omittedTest C R hC (u p).scalar)
    (omittedTest_family_measurable hC hR (fun p => (u p).scalar) hs)
  have hT (i j : Axis) :=
    transformSchwartz_measurable (fun p => omittedTest C R hC ((u p).potential i j))
      (omittedTest_family_measurable hC hR (fun p => (u p).potential i j) (ht i j))
  have hPosition : Measurable (fun q : Plane => (positionWeight q.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_positionWeight.comp measurable_fst)
  have hMomentum : Measurable (fun q : Plane => (momentumWeight q.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_momentumWeight.comp measurable_fst)
  rcases b with ⟨i, j⟩ | b
  · let K (q : Plane) (a : Axis) : ℂ := (q.1 a : ℂ)
    let S (q : Plane) (i j : Axis) : ℂ :=
      transformSchwartz (omittedTest C R hC ((u q.2).potential i j)) q.1
    have hc (i j : Axis) :=
      crossColumn_measurable K S cartesianCoordinate_measurable hT i j
    have hContract (i : Axis) : Measurable (fun q : Plane =>
        ∑ l : Axis, crossColumn (K q) (S q) i l * K q l) :=
      Finset.measurable_sum _ fun l _ => (hc i l).mul (cartesianCoordinate_measurable l)
    have hSq : Measurable (fun q : Plane => ∑ l : Axis, K q l ^ 2) :=
      Finset.measurable_sum _ fun l _ => (cartesianCoordinate_measurable l).pow_const _
    have hCotton : Measurable (fun q : Plane => cottonSymbol (K q) (S q) i j) := by
      unfold cottonSymbol
      have hTrace := hSq.mul ((hc i j).add (hc j i))
      have hFirst := (hContract i).mul (cartesianCoordinate_measurable j)
      have hSecond := (hContract j).mul (cartesianCoordinate_measurable i)
      exact measurable_const.mul ((hTrace.sub hFirst).sub hSecond)
    simp_rw [whiteTestSpectrum, fourierSlice_component]
    change Measurable (fun q : Plane => fieldScale c.hbar * (positionWeight q.1 : ℂ) *
      transformSchwartz (cottonTest ((u q.2).omitted (R := R) hC).potential i j) q.1)
    simp_rw [fourier_cottonTest]
    exact (measurable_const.mul hPosition).mul hCotton
  · simp_rw [whiteTestSpectrum, fourierSlice_component]
    exact (measurable_const.mul hMomentum).mul hS

theorem omittedSpectrum_measurable_of_positions (c : Constants) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (F : SpinPair → Plane → ℂ) (hF : ∀ i, Measurable (F i))
    (U V : Space3 → Component → CauchyTests)
    (hs : ∀ (b : Bool) p j y, (if b then V p j else U p j).scalar y =
      quadrature b (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 sc) (y, p)))
    (ht : ∀ (b : Bool) p j i l y, (if b then V p j else U p j).potential i l y =
      quadrature b (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 (tt i l)) (y, p)))
    (i : SpinPair) :
    Measurable (potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
      (fun p j => (V p j).omitted (R := R) hC) i) := by
  have hm (b : Bool) (a : Component) :
      Measurable (fun q : Plane => quadrature b (partialPosition
        (fun r => preCottonSpectrum c.hbar (column (screenFirst F) r.2 i.2) r.1 a) q)) :=
    (quadrature b).continuous.measurable.comp
      (partialPosition_measurable (preCottonSpectrum_measurable c.hbar F hF i.2 a))
  have hw (b : Bool) :
      Measurable (fun q : Plane =>
        whiteTestSpectrum c.hbar (((if b then V q.2 i.2 else U q.2 i.2)).omitted (R := R) hC) q.1 i.1) := by
    apply whiteOmittedSpectrum_measurable c hC hR (fun p => if b then V p i.2 else U p i.2)
    · convert hm b sc using 1
      exact funext fun q => hs b q.2 i.2 q.1
    · intro j l
      convert hm b (tt j l) using 1
      exact funext fun q => ht b q.2 i.2 j l q.1
  unfold potentialSpectrum
  exact (hw false).add ((hw true).const_mul Complex.I)

/-- The actual outgoing white mode has two real scalar and Cotton
potentials. Smoothness of the installed Cartesian symbol on the
nonzero-leg chart is the remaining symbol hypothesis. The distance
phase and the positive-band extension are proved here. -/
theorem exists_outgoingModePotentials {c : Constants} (A : Shear c) (T : Taper)
    {s : Set ℝ} (hs : MeasurableSet s) {D : ℝ}
    (hsD : s ⊆ closedBall (0 : ℝ) D) (H : Harmonics) (m : ModeIndex) (v : Radial)
    {a : ℝ → ℂ} (ha : IntegrableOn a s) (imaginary : Bool)
    (hEval : (⇑v : ℝ → ℂ) =ᵐ[volume] radialEvaluation T s a)
    (S : Shell 3 → Spins 3 → ℂ)
    (hK : A.K = WhiteSymbol.average (WhiteSymbol.scaledSymbol c A.cut S))
    {t : ℝ} (ht : 0 < t) (hT : tsupport T.χ ⊆ Ici t)
    (hSmooth : ∀ i p k, (∀ j, translatedTriple (k, p) j ≠ 0) →
      ContDiffAt ℝ ∞ (fun l : Space3 => contractedModeSymbol A T H m i (l, p)) k) :
    let F := outgoingModeRepresentative A T s H m a imaginary
    ∃ U V : Space3 → Component → CauchyTests,
      (∀ i, screenFirst (contractedMomentum A (TerminalRealFrame.whiteRow (mode H m v) imaginary)) i
        =ᵐ[volume] potentialSpectrum c.hbar U V i) ∧
      (∀ i, Measurable (potentialSpectrum c.hbar U V i)) ∧
      (∀ i q, screenFirst F i q = potentialSpectrum c.hbar U V i q) ∧
      (∀ (b : Bool) p j y, (if b then V p j else U p j).scalar y = quadrature b (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 sc) (y, p))) ∧
      (∀ (b : Bool) p j i l y, (if b then V p j else U p j).potential i l y = quadrature b (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 (tt i l)) (y, p))) ∧
      (∀ {C R : ℝ} (hC : 0 ≤ C), 1 ≤ R → ∀ i, Measurable
        (potentialSpectrum c.hbar (fun p j => (U p j).omitted (R := R) hC)
          (fun p j => (V p j).omitted (R := R) hC) i)) := by
  let F := outgoingModeRepresentative A T s H m a imaginary
  obtain ⟨U, V, hUncut, hSpec, hUS, hVS, hUT, hVT⟩ := exists_contractedPotentials A _ F
    (outgoingModeRepresentative_ae_eq A T s H m v a imaginary hEval)
    (outgoingModeRepresentative_band A T hs hsD H m ha imaginary S hK ht hT hSmooth)
  have hMeas : ∀ i, Measurable (F i) :=
    outgoingModeRepresentative_measurable A T hs hsD H m ha imaginary
  have hScalar (b : Bool) (p : Space3) (j : Component) (y : Space3) :
      (if b then V p j else U p j).scalar y = quadrature b (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 sc) (y, p)) := by
    cases b
    · exact hUS p j y
    · exact hVS p j y
  have hTensor (b : Bool) (p : Space3) (j : Component) (i l : Axis) (y : Space3) :
      (if b then V p j else U p j).potential i l y = quadrature b (partialPosition
        (fun q => preCottonSpectrum c.hbar (column (screenFirst F) q.2 j) q.1 (tt i l)) (y, p)) := by
    cases b
    · exact hUT p j i l y
    · exact hVT p j i l y
  refine ⟨U, V, hUncut, fun i => ?_, hSpec, hScalar, hTensor, fun {C R} hC hR =>
    omittedSpectrum_measurable_of_positions c hC hR F hMeas U V hScalar hTensor⟩
  rw [← funext (hSpec i)]
  exact screenFirst_measurable hMeas i

end QG.Scalar.Evaporation.TerminalModePotentials
