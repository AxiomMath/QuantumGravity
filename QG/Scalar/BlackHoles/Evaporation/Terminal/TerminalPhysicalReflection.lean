import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialSynthesis
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialInterval
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalReflectedOverlap
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRealFrame

/-! Volume V, `sp:V:det`. The physical signed reflection of the retained radial and angular
detector rows. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix
open QG.ScalarModel QG.ScalarModel.Null QG.Witness QG.Boson QG.Recognition

namespace QG.Scalar.Evaporation.TerminalPhysicalReflection

open QG.Geometry QG.Scalar.Barriers
open QG.ScalarModel.BH (Wave mode angularFiber waveGram)
open TerminalRadialWindow TerminalRadialPacketTail TerminalReflectedOverlap

private theorem project_neg (n : Space3) : Project (-n) = Project n := by
  ext i j
  simp [Project, PiLp.neg_apply]

private theorem crossMatrix_neg (n : Space3) : crossMatrix (-n) = -crossMatrix n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, PiLp.neg_apply]

/-- Under reversal of the Cartesian momentum, odd tensor modes acquire
one additional minus sign from the cross matrix. -/
def angularParity (i : ModeIndex) : ℝ :=
  if i.type = .odd then -((-1 : ℝ) ^ i.degree) else (-1 : ℝ) ^ i.degree

/-- The scalar white-coordinate rotation gives the scalar modes one
further minus sign under the reflected pairing. -/
def signedParity (i : ModeIndex) : ℝ :=
  if i.type = .scalar then -(angularParity i) else angularParity i

theorem signedParity_norm (i : ModeIndex) : ‖(signedParity i : ℂ)‖ = 1 := by
  rw [Complex.norm_real, signedParity, angularParity]
  split <;> split <;> simp

private theorem tensorHarmonic_neg (H : Harmonics) (i : ModeIndex)
    (hi : i.type ≠ .scalar) (n : Space3) :
    tensorHarmonic H i (-n) = angularParity i • tensorHarmonic H i n := by
  let m := i.degree - 2
  have hdegree : m + 1 + 1 = i.degree := by
    have h := i.high hi
    dsimp [m]
    omega
  let Y := H.atMode i
  let s : ℝ := (-1) ^ m
  have hY : ContDiff ℝ 2 Y := H.smooth i.degree i.component 2
  have hhom (a : ℝ) (x : Space3) : Y (a • x) = a ^ (m + 1 + 1) * Y x := by
    rw [hdegree]
    exact H.homogeneous i.degree i.component a x
  have hess : (Matrix.of fun a b : Axis => partialD (partialD Y a) b (-n)) =
      s • (Matrix.of fun a b : Axis => partialD (partialD Y a) b n) := by
    ext a b
    change partialD (partialD Y a) b (-n) = s * partialD (partialD Y a) b n
    rw [← neg_one_smul ℝ n]
    exact partialD_homogeneous (partialD_smooth (m := 1) hY a)
      (partialD_homogeneous (hY.of_le (by decide)) hhom a) b (-1) n
  have hT : sphereHess Y (-n) = s • sphereHess Y n := by
    simp only [sphereHess, TTproject, project_neg, hess, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_sub]
    congr 1
    rw [smul_smul]
    congr 1
    change s * _ / 2 = s * (_ / 2)
    ring
  have hX : crossMatrix (-n) * sphereHess Y (-n) =
      (-s) • (crossMatrix n * sphereHess Y n) := by
    rw [crossMatrix_neg, hT, Matrix.mul_smul, neg_mul, neg_smul, smul_neg]
  have hsign : (-1 : ℝ) ^ i.degree = s := by
    rw [← hdegree, pow_succ, pow_succ]
    ring
  change _ = (if i.type = .odd then -((-1 : ℝ) ^ i.degree) else (-1 : ℝ) ^ i.degree) • _
  rw [hsign]
  by_cases hp : i.type = .polar
  · simp only [tensorHarmonic, hp, ite_true]
    change _ • sphereHess Y (-n) = s • (_ • sphereHess Y n)
    rw [hT, smul_comm]
  · have ho : i.type = .odd := by
      cases h : i.type
      · exact False.elim (hi h)
      · rfl
      · exact False.elim (hp h)
    simp only [ho, ite_true, tensorHarmonic]
    change _ • ((2 : ℝ)⁻¹ • (crossMatrix (-n) * sphereHess Y (-n) + _ᵀ)) =
      (-s) • (_ • ((2 : ℝ)⁻¹ • (crossMatrix n * sphereHess Y n + _ᵀ)))
    rw [hX, Matrix.transpose_smul, ← smul_add, smul_comm (2 : ℝ)⁻¹ (-s),
      smul_comm (Real.sqrt _) (-s)]

theorem angularFiber_neg (H : Harmonics) (i : ModeIndex) (n : Space3) (a : Component) :
    angularFiber H i (-n) a = angularParity i * angularFiber H i n a := by
  by_cases hi : i.type = .scalar
  · have h := H.homogeneous i.degree i.component (-1) n
    rw [neg_one_smul] at h
    cases a <;> simp [angularFiber, angularParity, hi, Harmonics.atMode, h]
  · cases a with
    | inl a =>
      simpa only [angularFiber, hi, ite_false, Sum.elim_inl, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Mat3 => M a.1 a.2) (tensorHarmonic_neg H i hi n)
    | inr a => simp [angularFiber, hi]

theorem mode_realMate (H : Harmonics) (i : ModeIndex) (v : Wave) :
    realMate (mode H i v) =
      (angularParity i : ℂ) • mode H i (fun r => conj (v r)) := by
  funext k a
  simp only [realMate, mode, norm_neg, smul_neg, angularFiber_neg, map_div₀, map_mul,
    Complex.conj_ofReal, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
  ring

theorem mode_signedMate (H : Harmonics) (i : ModeIndex) (v : Wave) :
    signAmp (realMate (mode H i v)) =
      (signedParity i : ℂ) • mode H i (fun r => conj (v r)) := by
  rw [mode_realMate]
  funext k a
  by_cases hi : i.type = .scalar <;> cases a <;>
    simp [signAmp, sc, signedParity, hi, mode, angularFiber, smul_eq_mul]

/-- The physical reflected overlap is diagonal in the actual angular
list, with exactly the signed parity of its matching component. -/
theorem reflected_mode_pair (H : Harmonics) (i j : ModeIndex) (v w : Wave) :
    TerminalRealFrame.reflected (mode H i v) (mode H j w) =
      if i = j then (signedParity j : ℂ) * waveGram v (fun r => conj (w r)) else 0 := by
  rw [TerminalRealFrame.reflected_eq, mode_signedMate, pair_smul_right, mode_pair]
  split <;> simp

section Radial

open private kernel kernel_memLp from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
open private integrable_coefficient_plane from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalReflectedOverlap
open private oldLp_integral_sq from QG.Scalar.BlackHoles.Evaporation.Observations.OldAxisPlancherel

/-- The retained projection has a coefficient field on the literal
distance interval, with size controlled by the original radial norm. -/
theorem retained_synthesis_set (T : Taper) {s : Set ℝ} (hs : MeasurableSet s)
    (hfinite : volume s < ⊤) {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E)
    (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) :
    ∃ L : Radial →L[ℂ] Radial, ‖L‖ ^ 2 ≤ 2 ∧
      ∀ v : Radial, truncate b keep v = ∫ d in s, L v d • plane T d := by
  obtain ⟨L, hL, hRep⟩ := retained_synthesis T hs hfinite b keep w hEigen hkeep
  refine ⟨L, hL, fun v => ?_⟩
  rw [← integral_indicator hs, hRep]
  congr 1
  funext d
  by_cases hd : d ∈ s <;> simp [TerminalRadialWindow.row, hd]

private theorem synthesis_coefficient_energy {L : Radial →L[ℂ] Radial}
    (hL : ‖L‖ ^ 2 ≤ 2) (v : Radial) (s : Set ℝ) :
    Real.sqrt (∫ d in s, ‖L v d‖ ^ 2) ≤ Real.sqrt 2 * ‖v‖ := by
  have hNorm := oldLp_integral_sq (Lp.memLp (L v))
  rw [Lp.toLp_coeFn] at hNorm
  have hSq : ‖L v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ (‖L‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  have hRestricted : (∫ d in s, ‖L v d‖ ^ 2) ≤ 2 * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∫ d, ‖L v d‖ ^ 2 :=
        setIntegral_le_integral ((Lp.memLp (L v)).integrable_norm_pow (by decide))
          (.of_forall fun d => sq_nonneg _)
      _ ≤ _ := hNorm.trans_le hSq
  exact (Real.sqrt_le_sqrt hRestricted).trans_eq
    (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _)])

private def nonpositiveRestriction :
    Radial →L[ℝ] Lp ℂ 2 ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := (Ioi 0)ᶜ)))

private theorem nonpositiveRestriction_ae (v : Radial) :
    nonpositiveRestriction v =ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- Positive support of the taper passes to its coefficient superpositions
in the original radial L² space. -/
theorem synthesis_positive (T : Taper) (hT : tsupport T.χ ⊆ Ioi (0 : ℝ))
    {s : Set ℝ} (hfinite : (volume : Measure ℝ) s < ⊤)
    {a : Wave} (ha : MemLp a 2 (volume.restrict s)) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ,
      (∫ d in s, a d • plane T d : Radial) r = 0 := by
  let z : Radial := ∫ d in s, a d • plane T d
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hInt := integrable_coefficient_plane T ha
  have hZero (d : ℝ) : nonpositiveRestriction (a d • plane T d) = 0 := by
    apply Lp.ext
    filter_upwards [nonpositiveRestriction_ae (a d • plane T d),
      ae_restrict_of_ae (Lp.coeFn_smul (a d) (plane T d)),
      ae_restrict_of_ae ((kernel_memLp T d).coeFn_toLp),
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ))).compl,
      Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ)]
      with r hres hsmul hplane hr hz
    have hχ := image_eq_zero_of_notMem_tsupport (fun hr' => hr (hT hr'))
    rw [hres, hsmul]
    change a d * plane T d r = _
    rw [show plane T d r = kernel T d r from hplane, hz]
    simp [kernel, hχ]
  have hz : nonpositiveRestriction z = 0 := by
    rw [show z = ∫ d in s, a d • plane T d from rfl, ← nonpositiveRestriction.integral_comp_comm hInt]
    simp [hZero]
  filter_upwards [nonpositiveRestriction_ae z,
    Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ)] with r hres hzero
  rwa [hz, hzero, eq_comm] at hres

theorem retained_positive (T : Taper) (hT : tsupport T.χ ⊆ Ioi (0 : ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) (hfinite : volume s < ⊤)
    {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) (v : Radial) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ, (truncate b keep v) r = 0 := by
  obtain ⟨L, _, hRep⟩ := retained_synthesis_set T hs hfinite b keep w hEigen hkeep
  rw [hRep]
  exact synthesis_positive T hT hfinite ((Lp.memLp (L v)).restrict s)

theorem waveGram_radial (v w : Radial)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ, v r = 0) :
    waveGram v w = ⟪v, w⟫_ℂ := by
  rw [waveGram, L2.inner_def]
  simp only [RCLike.inner_apply']
  have hf : Integrable (fun r => conj (v r) * w r) (volume : Measure ℝ) :=
    (Lp.memLp v).star.integrable_mul (Lp.memLp w)
  have hzero : ∫ r in (Ioi (0 : ℝ))ᶜ, conj (v r) * w r = 0 := by
    calc
      _ = ∫ _ in (Ioi (0 : ℝ))ᶜ, (0 : ℂ) :=
        integral_congr_ae (hv.mono fun r h => by simp [h])
      _ = 0 := by simp
  have h := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf
  rwa [hzero, add_zero] at h

theorem waveGram_radial_reflected (v w : Radial)
    (hv : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ, v r = 0) :
    waveGram v (fun r => conj (w r)) = ⟪v, conjugate w⟫_ℂ := by
  rw [← waveGram_radial v (conjugate w) hv, waveGram, waveGram]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (conjugate_ae w)] with r hr
  rw [hr]

/-- The reflected overlap on the half-threshold radial list is uniformly
rapid as an estimate on every pair of vectors, with their original
radial norms as factors. -/
theorem retained_radial_overlap_rapid (T : ℝ → Taper) (C K : ℝ)
    (hsmooth : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ D ≥ 0, ∀ R, 1 ≤ R →
      derivativeL1 (taperSquare (T R)) n ≤ D * R ^ (K + 3 * (n : ℝ) / 2)) (p : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ),
        (∀ i, concentration (T R) (detectorInterval C R) measurableSet_Icc (b i) =
          (w i : ℂ) • b i) →
        (∀ i ∈ keep, 1 / 2 ≤ w i) →
        ∀ v z : Radial,
          ‖⟪truncate b keep v, conjugate (truncate b keep z)⟫_ℂ‖ ≤
            A * R ^ (-p) * ‖v‖ * ‖z‖ := by
  obtain ⟨A, hA, hDecay⟩ := detector_coefficient_overlap_rapid T C K hsmooth hbudget p
  refine ⟨2 * A, by positivity, fun R hR _ b keep w hEigen hkeep v z => ?_⟩
  let s := detectorInterval C R
  have hs : MeasurableSet s := measurableSet_Icc
  obtain ⟨L, hL, hRep⟩ := retained_synthesis_set (T R) hs
    (detectorInterval_volume_lt_top C R) b keep w hEigen hkeep
  rw [hRep v, hRep z]
  calc
    _ ≤ A * R ^ (-p) * Real.sqrt (∫ d in s, ‖L v d‖ ^ 2) *
        Real.sqrt (∫ d in s, ‖L z d‖ ^ 2) :=
      hDecay R hR ((Lp.memLp (L v)).restrict s) ((Lp.memLp (L z)).restrict s)
    _ ≤ A * R ^ (-p) * (Real.sqrt 2 * ‖v‖) * (Real.sqrt 2 * ‖z‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (synthesis_coefficient_energy hL v s) (by positivity))
        (synthesis_coefficient_energy hL z s) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = (Real.sqrt 2) ^ 2 * A * R ^ (-p) * ‖v‖ * ‖z‖ := by ring
        _ = _ := by rw [Real.sq_sqrt (by norm_num)]

end Radial

section Physical

open private tensorHarmonic_screen from QG.Scalar.BlackHoles.Evaporation.Observations.EarModes

private theorem radial_div_memLp (v : Radial) :
    MemLp (fun k : Space3 => v ‖k‖ / (‖k‖ : ℂ)) 2 volume := by
  have hv := (Lp.stronglyMeasurable v).measurable.comp (measurable_norm (α := Space3))
  have hm := hv.div (Complex.continuous_ofReal.measurable.comp measurable_norm)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  change Integrable (fun k : Space3 => (fun r : ℝ => ‖v r / (r : ℂ)‖ ^ 2) ‖k‖) volume
  apply (integrable_fun_norm_addHaar (volume : Measure Space3)
    (f := fun r : ℝ => ‖v r / (r : ℂ)‖ ^ 2)).mpr
  have hDim : Module.finrank ℝ Space3 - 1 = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2
    rw [finrank_euclideanSpace_fin]
  rw [hDim]
  have h : IntegrableOn (fun r : ℝ => ‖v r‖ ^ 2) (Ioi (0 : ℝ)) :=
    ((Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn
  apply (integrableOn_congr_fun _ measurableSet_Ioi).mpr h
  intro r hr
  have hrpos : 0 < r := hr
  norm_num [smul_eq_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le, div_pow]
  field_simp

/-- Every radial L² representative forms a valid scalar, odd, or polar
physical amplitude after the exact inverse-radius conversion. -/
theorem mode_radial_valid (H : Harmonics) (i : ModeIndex) (v : Radial) :
    Amplitude (mode H i v) := by
  refine ⟨fun a => ?_, .of_forall ?_⟩
  · let A (k : Space3) := angularFiber H i (‖k‖⁻¹ • k) a
    have hA : Measurable A := by
      apply measurable_of_continuousOn_compl_singleton (0 : Space3)
      exact (angularFiber_continuousOn H i a).comp
        ((continuous_norm.continuousOn.inv₀ (fun k hk => norm_ne_zero_iff.mpr hk)).smul
          continuous_id.continuousOn)
        (fun k hk => smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hk)) hk)
    have hAngular : ContinuousOn (fun n : Space3 => angularFiber H i n a)
        (Metric.sphere 0 1) :=
      (angularFiber_continuousOn H i a).mono (fun n hn => by
        have h := mem_sphere_zero_iff_norm.mp hn
        exact norm_ne_zero_iff.mp (by rw [h]; norm_num))
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space3) 1).exists_bound_of_continuousOn hAngular
    have hv := (Lp.stronglyMeasurable v).measurable.comp (measurable_norm (α := Space3))
    have hM : Measurable (fun k => mode H i v k a) :=
      (hv.mul (Complex.continuous_ofReal.measurable.comp hA)).div
        (Complex.continuous_ofReal.measurable.comp measurable_norm)
    apply ((radial_div_memLp v).norm.const_mul (max B 0)).mono' hM.aestronglyMeasurable
    refine .of_forall fun k => ?_
    by_cases hk : k = 0
    · subst k
      simp [mode]
    · have hn : ‖‖k‖⁻¹ • k‖ = 1 := norm_smul_inv_norm hk
      have h := (hB _ (mem_sphere_zero_iff_norm.mpr hn)).trans (le_max_left B 0)
      change ‖v ‖k‖ * (A k : ℂ) / (‖k‖ : ℂ)‖ ≤ max B 0 * ‖v ‖k‖ / (‖k‖ : ℂ)‖
      rw [show v ‖k‖ * (A k : ℂ) / (‖k‖ : ℂ) =
        (A k : ℂ) * (v ‖k‖ / (‖k‖ : ℂ)) by ring, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · intro k
    by_cases hi : i.type = .scalar
    · simp [Screen, mode, tt, angularFiber, hi]
    by_cases hk : k = 0
    · subst k
      simp [Screen, mode]
    let n := ‖k‖⁻¹ • k
    have hn : ‖n‖ = 1 := norm_smul_inv_norm hk
    obtain ⟨hs, ht, hm⟩ := tensorHarmonic_screen H i hn
    let U := tensorHarmonic H i n
    have hsym (a b : Axis) : U a b = U b a :=
      (congrArg (fun M : Mat3 => M a b) hs).symm
    have htrace : ∑ a, U a a = 0 := ht
    have hmul (b : Axis) : ∑ a, k a * U a b = 0 := by
      have hu : ∑ a, U b a * n a = 0 := congrFun hm b
      have hk' : k = ‖k‖ • n := by
        dsimp [n]
        rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hk)]
      calc
        _ = ‖k‖ * (∑ a, U b a * n a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hsym a b, congrArg (fun k' : Space3 => k' a) hk']
          change ‖k‖ * n a * U b a = _
          ring
        _ = 0 := by rw [hu, mul_zero]
    simp only [Screen, mode, tt, angularFiber, hi, ite_false, Sum.elim_inl]
    change (∀ a b, v ‖k‖ * (U a b : ℂ) / ‖k‖ = v ‖k‖ * (U b a : ℂ) / ‖k‖) ∧ _ ∧ _
    refine ⟨fun a b => by rw [hsym], ?_, fun b => ?_⟩
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← Complex.ofReal_sum, htrace]
      simp
    · simp_rw [← mul_div_assoc, mul_left_comm (_ : ℂ) (v ‖k‖)]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      push_cast [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [hmul]
      simp

end Physical

section AngularSum

variable {α : Type*} [Fintype α]

/-- The physical synthesis on a finite list of distinct angular lines. -/
def physicalSum (H : Harmonics) (angularLine : α ↪ ModeIndex) (v : α → Radial) : Amp :=
  ∑ i, mode H (angularLine i) (v i)

private theorem pair_sum_right {β : Type*} (s : Finset β) {f : Amp} (hf : Amplitude f)
    (g : β → Amp) (hg : ∀ j, Amplitude (g j)) :
    Amplitude (∑ j ∈ s, g j) ∧ pairAmp f (∑ j ∈ s, g j) = ∑ j ∈ s, pairAmp f (g j) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_amplitude, pairAmp]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, pair_add_right (hg j) ih.1 hf, ih.2]
    exact ⟨amplitude_add (hg j) ih.1, rfl⟩

private theorem pair_double_sum (f g : α → Amp) (hf : ∀ i, Amplitude (f i))
    (hg : ∀ j, Amplitude (g j)) :
    pairAmp (∑ i, f i) (∑ j, g j) = ∑ i, ∑ j, pairAmp (f i) (g j) := by
  have hG : Amplitude (∑ j, g j) :=
    (pair_sum_right Finset.univ zero_amplitude g hg).1
  rw [← pair_conj, (pair_sum_right Finset.univ hG f hf).2, map_sum]
  simp only [pair_conj]
  exact Finset.sum_congr rfl fun i _ => (pair_sum_right Finset.univ (hf i) g hg).2

private theorem signed_mate_sum {β : Type*} (s : Finset β) (f : β → Amp) :
    signAmp (realMate (∑ i ∈ s, f i)) = ∑ i ∈ s, signAmp (realMate (f i)) := by
  induction s using Finset.induction_on with
  | empty => funext k a; simp [signAmp, realMate]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mate_add_apply, ← ih]
    funext k a
    by_cases ha : a = sc <;> simp [signAmp, ha, add_comm]

private theorem sum_angular_diagonal (angularLine : α ↪ ModeIndex) (f : α → α → ℂ) :
    (∑ i, ∑ j, if angularLine i = angularLine j then f i j else 0) = ∑ i, f i i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    exact ite_eq_right (Ne.symm fun h => hij (angularLine.injective h))
  · simp

theorem physicalSum_valid (H : Harmonics) (angularLine : α ↪ ModeIndex) (v : α → Radial) :
    Amplitude (physicalSum H angularLine v) :=
  (pair_sum_right Finset.univ zero_amplitude _ (fun i => mode_radial_valid H (angularLine i) (v i))).1

/-- The physical one-particle pairing of positive radial amplitudes is
the direct sum pairing on the retained angular lines. -/
theorem physicalSum_pair (H : Harmonics) (angularLine : α ↪ ModeIndex) (v z : α → Radial)
    (hv : ∀ i, ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ, v i r = 0) :
    pairAmp (physicalSum H angularLine v) (physicalSum H angularLine z) =
      ∑ i, ⟪v i, z i⟫_ℂ := by
  rw [physicalSum, physicalSum, pair_double_sum _ _
    (fun i => mode_radial_valid H (angularLine i) (v i))
    (fun j => mode_radial_valid H (angularLine j) (z j))]
  simp_rw [mode_pair]
  rw [sum_angular_diagonal]
  exact Finset.sum_congr rfl fun i _ => waveGram_radial _ _ (hv i)

/-- Signed reflection is diagonal across the angular summands. The scalar
rotation affects only the real unit sign. -/
theorem physicalSum_reflected (H : Harmonics) (angularLine : α ↪ ModeIndex)
    (v z : α → Radial)
    (hv : ∀ i, ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ, v i r = 0) :
    TerminalRealFrame.reflected (physicalSum H angularLine v) (physicalSum H angularLine z) =
      ∑ i, (signedParity (angularLine i) : ℂ) * ⟪v i, conjugate (z i)⟫_ℂ := by
  rw [TerminalRealFrame.reflected_eq, physicalSum, physicalSum, signed_mate_sum,
    pair_double_sum _ _ (fun i => mode_radial_valid H (angularLine i) (v i))
      (fun j => sign_valid (mate_valid (mode_radial_valid H (angularLine j) (z j))))]
  simp_rw [← TerminalRealFrame.reflected_eq, reflected_mode_pair]
  rw [sum_angular_diagonal]
  exact Finset.sum_congr rfl fun i _ => by rw [waveGram_radial_reflected _ _ (hv i)]

end AngularSum

/-- The uniform rapid bound for the signed white overlap of projected
physical rows. The direct-sum radial energy factors carry no angular
multiplicity loss. -/
theorem retained_physical_overlap_rapid (T : ℝ → Taper) (C K : ℝ)
    (hSupport : ∀ R, 1 ≤ R → tsupport (T R).χ ⊆ Ioi (0 : ℝ))
    (hsmooth : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ D ≥ 0, ∀ R, 1 ≤ R →
      derivativeL1 (taperSquare (T R)) n ≤ D * R ^ (K + 3 * (n : ℝ) / 2)) (p : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ),
        (∀ i, concentration (T R) (detectorInterval C R) measurableSet_Icc (b i) =
          (w i : ℂ) • b i) →
        (∀ i ∈ keep, 1 / 2 ≤ w i) →
        ∀ {α : Type*} [Fintype α] (H : Harmonics) (angularLine : α ↪ ModeIndex)
          (v z : α → Radial),
          ‖TerminalRealFrame.reflected
            (physicalSum H angularLine (fun i => truncate b keep (v i)))
            (physicalSum H angularLine (fun i => truncate b keep (z i)))‖ ≤
          A * R ^ (-p) * Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
  obtain ⟨A, hA, hDecay⟩ := retained_radial_overlap_rapid T C K hsmooth hbudget p
  refine ⟨A, hA, fun R hR _ b keep w hEigen hkeep _ _ H angularLine v z => ?_⟩
  rw [physicalSum_reflected _ _ _ _ (fun i => retained_positive (T R) (hSupport R hR)
    measurableSet_Icc (detectorInterval_volume_lt_top C R) b keep w hEigen hkeep (v i))]
  have hB : 0 ≤ A * R ^ (-p) := by positivity
  calc
    _ ≤ ∑ i, ‖(signedParity (angularLine i) : ℂ) *
        ⟪truncate b keep (v i), conjugate (truncate b keep (z i))⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i, (A * R ^ (-p)) * (‖v i‖ * ‖z i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, signedParity_norm, one_mul, ← mul_assoc]
      exact hDecay R hR b keep w hEigen hkeep (v i) (z i)
    _ = (A * R ^ (-p)) * ∑ i, ‖v i‖ * ‖z i‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖z i‖)) hB

section RetainedList

private theorem truncate_basis_of_mem {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E)
    (keep : Finset ι) (i : keep) : truncate b keep (b i) = b i := by
  rw [truncateApply, Finset.sum_eq_single i.val]
  · simp [b.orthonormal.1]
  · intro j _ h
    simp [orthonormal_iff_ite.mp b.orthonormal, h]
  · exact fun h => False.elim (h i.property)

theorem retained_basis_positive (T : Taper) (hT : tsupport T.χ ⊆ Ioi (0 : ℝ))
    {s : Set ℝ} (hs : MeasurableSet s) (hfinite : volume s < ⊤)
    {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) (i : keep) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ))ᶜ, b i r = 0 := by
  simpa only [truncate_basis_of_mem b keep i] using
    retained_positive T hT hs hfinite b keep w hEigen hkeep (b i)

/-- The physical angular mode times one retained radial eigenvector. -/
def retainedRow {α : Type*} {ι : Type} (H : Harmonics) (angularLine : α ↪ ModeIndex)
    (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (i : α × keep) : Amp :=
  mode H (angularLine i.1) (b i.2)

theorem retainedRow_valid {α : Type*} {ι : Type} (H : Harmonics)
    (angularLine : α ↪ ModeIndex) (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι)
    (i : α × keep) : Amplitude (retainedRow H angularLine b keep i) :=
  mode_radial_valid H (angularLine i.1) (b i.2)

theorem retainedRow_pair {α : Type*} {ι : Type} (H : Harmonics) (angularLine : α ↪ ModeIndex)
    (T : Taper) (hT : tsupport T.χ ⊆ Ioi (0 : ℝ)) {s : Set ℝ} (hs : MeasurableSet s)
    (hfinite : volume s < ⊤) (b : HilbertBasis ι ℂ radialHilbert.E)
    (keep : Finset ι) (w : ι → ℝ)
    (hEigen : ∀ i, concentration T s hs (b i) = (w i : ℂ) • b i)
    (hkeep : ∀ i ∈ keep, 1 / 2 ≤ w i) (i j : α × keep) :
    pairAmp (retainedRow H angularLine b keep i) (retainedRow H angularLine b keep j) =
      if i = j then 1 else 0 := by
  unfold retainedRow
  rw [mode_pair, waveGram_radial _ _ (retained_basis_positive T hT hs hfinite b keep w hEigen
    hkeep i.2), orthonormal_iff_ite.mp b.orthonormal]
  have hAngular : angularLine i.1 = angularLine j.1 ↔ i.1 = j.1 := angularLine.injective.eq_iff
  have hRadial : (i.2 : ι) = (j.2 : ι) ↔ i.2 = j.2 := Subtype.coe_injective.eq_iff
  simp only [Prod.ext_iff, hAngular, hRadial]
  by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2 <;> simp [hi, hj]

/-- The bound on the individual orthonormal physical rows of the
angular product with the half-threshold radial list. -/
theorem retainedRow_overlap_rapid (T : ℝ → Taper) (C K : ℝ)
    (hSupport : ∀ R, 1 ≤ R → tsupport (T R).χ ⊆ Ioi (0 : ℝ))
    (hsmooth : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ D ≥ 0, ∀ R, 1 ≤ R →
      derivativeL1 (taperSquare (T R)) n ≤ D * R ^ (K + 3 * (n : ℝ) / 2)) (p : ℝ) :
    ∃ A ≥ 0, ∀ R, 1 ≤ R →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ radialHilbert.E) (keep : Finset ι) (w : ι → ℝ),
        (∀ i, concentration (T R) (detectorInterval C R) measurableSet_Icc (b i) =
          (w i : ℂ) • b i) →
        (∀ i ∈ keep, 1 / 2 ≤ w i) →
        ∀ {α : Type*} (H : Harmonics) (angularLine : α ↪ ModeIndex) (i j : α × keep),
          ‖TerminalRealFrame.reflected (retainedRow H angularLine b keep i)
            (retainedRow H angularLine b keep j)‖ ≤ A * R ^ (-p) := by
  obtain ⟨A, hA, hDecay⟩ := retained_radial_overlap_rapid T C K hsmooth hbudget p
  refine ⟨A, hA, fun R hR _ b keep w hEigen hkeep _ H angularLine i j => ?_⟩
  unfold retainedRow
  rw [reflected_mode_pair]
  split
  · rw [norm_mul, signedParity_norm, one_mul, waveGram_radial_reflected _ _
      (retained_basis_positive (T R) (hSupport R hR) measurableSet_Icc
        (detectorInterval_volume_lt_top C R) b keep w hEigen hkeep i.2)]
    have h := hDecay R hR b keep w hEigen hkeep (b i.2) (b j.2)
    simpa only [truncate_basis_of_mem b keep i.2, truncate_basis_of_mem b keep j.2,
      b.orthonormal.1, mul_one] using h
  · rw [norm_zero]
    positivity

/-- A uniform rapid budget over all members of a finite list, in the
filter form consumed by the real white Gram theorem. -/
theorem uniform_rapid_envelope {n : ℝ → ℕ} (f : (R : ℝ) → Fin (n R) → Amp)
    (h : ∀ p > (0 : ℝ), ∃ A ≥ 0, ∀ R, 1 ≤ R → ∀ i j,
      ‖TerminalRealFrame.reflected (f R i) (f R j)‖ ≤ A * R ^ (-p)) :
    ∃ ε : ℝ → ℝ, rapid atTop id ε ∧
      ∀ R, 1 ≤ R → ∀ i j, ‖TerminalRealFrame.reflected (f R i) (f R j)‖ ≤ ε R := by
  let values (R : ℝ) := insert 0 (range fun ij : Fin (n R) × Fin (n R) =>
    ‖TerminalRealFrame.reflected (f R ij.1) (f R ij.2)‖)
  let ε (R : ℝ) := sSup (values R)
  have hValues (p A R : ℝ) (hA : 0 ≤ A) (hR : 1 ≤ R)
      (hP : ∀ i j, ‖TerminalRealFrame.reflected (f R i) (f R j)‖ ≤ A * R ^ (-p)) :
      ∀ x ∈ values R, x ≤ A * R ^ (-p) := by
    intro x hx
    rcases (mem_insert_iff.mp hx) with rfl | ⟨⟨i, j⟩, rfl⟩
    · positivity
    · exact hP i j
  have hBdd (R : ℝ) (hR : 1 ≤ R) : BddAbove (values R) := by
    obtain ⟨A, hA, hP⟩ := h 1 zero_lt_one
    exact ⟨A * R ^ (-(1 : ℝ)), hValues 1 A R hA hR (hP R hR)⟩
  have hNonneg (R : ℝ) (hR : 1 ≤ R) : 0 ≤ ε R :=
    le_csSup (hBdd R hR) (mem_insert _ _)
  refine ⟨ε, ?_, fun R hR i j => le_csSup (hBdd R hR) (mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  intro p hp
  obtain ⟨A, hA, hP⟩ := h p hp
  refine ⟨A + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [abs_of_nonneg (hNonneg R hR), id_eq, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hSup : ε R ≤ A * R ^ (-p) :=
    csSup_le ⟨0, mem_insert _ _⟩ (hValues p A R hA hR (hP R hR))
  exact hSup.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end RetainedList

end QG.Scalar.Evaporation.TerminalPhysicalReflection
