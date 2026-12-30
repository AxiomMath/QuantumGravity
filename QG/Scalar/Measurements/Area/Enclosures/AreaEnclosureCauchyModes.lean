import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyRegular
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates

/-! Compact real Cauchy profiles in the original scalar, odd and polar angular modes. -/

noncomputable section

open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Boson QG.Scalar.Records QG.Scalar.Barriers
open scoped Classical ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private tipMathlibFrequency tipMathlibFrequency_continuous tipMathlibFrequency_dom
  tipMathlibFrequency_inverse from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyRegular
open private transform1_normalized_fourier from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyProfile
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private tip_pull_ae tipChart_factor from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenPolar
open private solidModeVector_memLp from QG.Scalar.BlackHoles.Records.Outgoing.SolidAngleModes
open private ae_radius_section from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScreenCoordinates

set_option maxHeartbeats 900000

local instance cauchyModesFiniteSolid : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance cauchyModesCompactAngle : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
local instance : CompleteSpace areaAngularScreen := areaAngularScreen_isClosed.completeSpace_coe

/-- The literal real plane-offset profile integrated against the original
Cartesian angular row in the original solid-angle measure. -/
def areaEnclosureModeCauchyProfile (b : ℝ) (z : Label) (j : ModeIndex) (s : ℝ) : ℝ :=
  ∫ n : Angle, ∑ i, angularFiber modes j n.val i * areaEnclosureCauchyProfile b z n i s ∂solid

/-- The signed Cauchy frequency of the same original angular row. -/
def areaEnclosureModeCauchyFrequency (b : ℝ) (z : Label) (j : ModeIndex) (p : ℝ) : ℂ :=
  solidModeCoefficient modes j (fun n => WithLp.toLp 2 (areaEnclosureTipCauchyFrequency b z p n))

private abbrev AngularSection := C(Angle, RealFrameFibre)
private abbrev AngularModes := lp (fun _ : ModeIndex => ℂ) 2

private def angularAnalysis : AngularSection →L[ℂ] AngularModes :=
  areaAngularScreenBasis.repr.toLinearIsometry.toContinuousLinearMap.comp
    (areaAngularScreen.orthogonalProjectionOnto.comp (ContinuousMap.toLp 2 solid ℂ))

private theorem angularAnalysis_apply (v : AngularSection) (j : ModeIndex) :
    angularAnalysis v j = solidModeCoefficient modes j v := by
  change areaAngularScreenBasis.repr
    (areaAngularScreen.orthogonalProjectionOnto (ContinuousMap.toLp 2 solid ℂ v)) j = _
  rw [HilbertBasis.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    areaAngularScreenBasis_row, solidModeCoefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(solidModeVector_memLp modes j).coeFn_toLp,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) solid v] with n hn hv
  rw [show solidModeLp modes j n = solidModeVector modes j n from hn, hv]

private def frequencySection (b : ℝ) (z : Label) (ξ : ℝ) : AngularSection where
  toFun n := WithLp.toLp 2 (fun i => tipMathlibFrequency b z i n ξ)
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp
    apply continuous_pi
    intro i
    change Continuous ((fun q : Angle × ℝ => tipMathlibFrequency b z i q.1 q.2) ∘
      fun n : Angle => (n, ξ))
    exact (tipMathlibFrequency_continuous b z i).comp (continuous_id.prodMk continuous_const)

private theorem frequencySection_continuous (b : ℝ) (z : Label) :
    Continuous (frequencySection b z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous ((WithLp.toLp 2) ∘ (fun q : ℝ × Angle => fun i : Component =>
    tipMathlibFrequency b z i q.2 q.1))
  apply (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp
  apply continuous_pi
  intro i
  change Continuous ((fun q : Angle × ℝ => tipMathlibFrequency b z i q.1 q.2) ∘ Prod.swap)
  exact (tipMathlibFrequency_continuous b z i).comp continuous_swap

private theorem fibre_norm_le_sum (v : RealFrameFibre) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  have he : v = ∑ i, PiLp.single 2 i (v i) := by
    apply PiLp.ext
    intro i
    change v i = (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i)
      (∑ j, PiLp.single 2 j (v j))
    rw [map_sum, Finset.sum_eq_single i]
    · exact (PiLp.single_eq_same (β := fun _ : Component => ℂ) 2 i (v i)).symm
    · intro j _ hj
      exact PiLp.single_eq_of_ne (β := fun _ : Component => ℂ) 2 (Ne.symm hj) (v j)
    · simp
  conv_lhs => rw [he]
  simpa only [PiLp.norm_single] using
    (norm_sum_le (Finset.univ : Finset Component) (fun i => PiLp.single 2 i (v i)))

private theorem frequencySection_moments (b : ℝ) (z : Label) (m : ℕ) :
    Integrable (fun ξ => ‖ξ‖^m * ‖frequencySection b z ξ‖) volume := by
  choose B _hB hBi hD using fun i : Component => tipMathlibFrequency_dom b z i m
  have hi : Integrable (fun ξ => ∑ i, ‖B i ξ‖) volume :=
    integrable_finsetSum _ fun i _ => (hBi i).norm
  refine hi.mono' ?_ (.of_forall fun ξ => ?_)
  · exact ((continuous_norm.pow m).mul (frequencySection_continuous b z).norm).aestronglyMeasurable
  · have hn : 0 ≤ ‖ξ‖ ^ m := by positivity
    have he :
        ‖‖ξ‖^m * ‖frequencySection b z ξ‖‖ = ‖(‖ξ‖^m) • frequencySection b z ξ‖ := by
      rw [Real.norm_of_nonneg (mul_nonneg hn (norm_nonneg _)), norm_smul, Real.norm_of_nonneg hn]
    rw [he]
    apply (ContinuousMap.norm_le (‖ξ‖^m • frequencySection b z ξ)
      (Finset.sum_nonneg fun i _ => norm_nonneg (B i ξ))).2
    intro n
    rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg hn]
    calc
      _ ≤ ‖ξ‖^m * (∑ i, ‖frequencySection b z ξ n i‖) :=
        mul_le_mul_of_nonneg_left (fibre_norm_le_sum _) hn
      _ = ∑ i, ‖ξ‖^m * ‖frequencySection b z ξ n i‖ := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hD i ξ n).trans (le_abs_self _)

private theorem frequencySection_integrable (b : ℝ) (z : Label) :
    Integrable (frequencySection b z) volume := by
  apply (integrable_norm_iff (frequencySection_continuous b z).aestronglyMeasurable).1
  simpa using frequencySection_moments b z 0

private theorem continuousLinearMap_fourierInv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F)
    {f : ℝ → E} (hf : Integrable f volume) (s : ℝ) :
    L (𝓕⁻ f s) = 𝓕⁻ (L ∘ f) s := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  have hCont : Continuous fun ξ : ℝ => Complex.exp (↑(2*Real.pi*⟪ξ,s⟫_ℝ) * Complex.I) := by
    have hh : Continuous (fun ξ : ℝ => ⟪ξ,s⟫_ℝ) := continuous_id.inner continuous_const
    fun_prop
  have hIntegrable : Integrable (fun ξ : ℝ =>
      Complex.exp (↑(2*Real.pi*⟪ξ,s⟫_ℝ) * Complex.I) • f ξ) volume := by
    refine hf.norm.mono' (hCont.aestronglyMeasurable.smul hf.aestronglyMeasurable) (.of_forall fun ξ => ?_)
    simp [norm_smul, Complex.norm_exp, Complex.mul_re]
  rw [← L.integral_comp_comm hIntegrable]
  simp only [Function.comp_apply, map_smul]

private theorem frequencySection_inverse_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (n : Angle) (i : Component) :
    (𝓕⁻ (frequencySection b z) s) n i = (areaEnclosureCauchyProfile b z n i s : ℂ) := by
  let L := (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp
    (ContinuousMap.evalCLM ℂ n)
  change L (𝓕⁻ (frequencySection b z) s) = _
  rw [continuousLinearMap_fourierInv L (frequencySection_integrable b z)]
  exact congrFun (tipMathlibFrequency_inverse hab z hQ hP n i) s

private theorem frequencySection_inverse_support {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    tsupport (𝓕⁻ (frequencySection b z)) ⊆ Icc (b-a) (b+a) := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra hn
  apply hs
  apply ContinuousMap.ext
  intro n
  apply PiLp.ext
  intro i
  rw [frequencySection_inverse_apply hab z hQ hP]
  have hzero := image_eq_zero_of_notMem_tsupport (f := areaEnclosureCauchyProfile b z n i)
    (fun h => hn (areaEnclosureCauchyProfile_support_closed z hQ hP n i h))
  simp [hzero]

/-- All of the literal Cauchy angular coefficients together form one
square-summable vector at each offset. -/
def areaEnclosureCauchyModeFamily (b : ℝ) (z : Label) (s : ℝ) : AngularModes :=
  angularAnalysis (𝓕⁻ (frequencySection b z) s)

private theorem rowInner (j : ModeIndex) (n : Angle) (v : RealFrameFibre) :
    ⟪solidModeVector modes j n, v⟫_ℂ = ∑ i, (angularFiber modes j n.val i : ℂ) * v i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪(angularFiber modes j n.val i : ℂ), v i⟫_ℂ = _
  rw [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

/-- Every coordinate of the joint offset family is the literal real
angular average of the physical Cauchy profile. -/
theorem areaEnclosureCauchyModeFamily_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (j : ModeIndex) :
    areaEnclosureCauchyModeFamily b z s j = (areaEnclosureModeCauchyProfile b z j s : ℂ) := by
  rw [areaEnclosureCauchyModeFamily, angularAnalysis_apply, solidModeCoefficient,
    areaEnclosureModeCauchyProfile, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun n => by
    dsimp only
    simp only [rowInner, frequencySection_inverse_apply hab z hQ hP,
      Complex.ofReal_sum, Complex.ofReal_mul]

/-- Smoothness holds in the square-summable angular norm itself and the
entire family has one common compact subset of the physical offset band. -/
theorem areaEnclosureCauchyModeFamily_regular {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    ContDiff ℝ ∞ (areaEnclosureCauchyModeFamily b z) ∧
      tsupport (areaEnclosureCauchyModeFamily b z) ⊆ Icc (b-a) (b+a) := by
  constructor
  · have hInv : ContDiff ℝ ∞ (𝓕⁻ (frequencySection b z)) := by
      apply contDiff_infty.mpr
      intro m
      have hFourier := Real.contDiff_fourier (N := (m : ℕ∞))
        (f := frequencySection b z) (fun k _ => frequencySection_moments b z k)
      rw [show 𝓕⁻ (frequencySection b z) = (fun s => 𝓕 (frequencySection b z) (-s)) from
        funext (Real.fourierInv_eq_fourier_neg (frequencySection b z))]
      exact hFourier.comp contDiff_neg
    exact (angularAnalysis.restrictScalars ℝ).contDiff.comp hInv
  · apply closure_minimal _ isClosed_Icc
    intro s hs
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport
      (f := 𝓕⁻ (frequencySection b z)) (fun h => hn (frequencySection_inverse_support hab z hQ hP h))
    apply hs
    rw [areaEnclosureCauchyModeFamily, hz, map_zero]

private theorem angularAnalysis_frequency (b : ℝ) (z : Label) (j : ModeIndex) (ξ : ℝ) :
    angularAnalysis (frequencySection b z ξ) j =
      (Real.sqrt (2*Real.pi) : ℂ) * areaEnclosureModeCauchyFrequency b z j ((2*Real.pi)*ξ) := by
  rw [angularAnalysis_apply, areaEnclosureModeCauchyFrequency, solidModeCoefficient,
    solidModeCoefficient, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun n => by
    have h : frequencySection b z ξ n = (Real.sqrt (2*Real.pi) : ℂ) •
        WithLp.toLp 2 (areaEnclosureTipCauchyFrequency b z ((2*Real.pi)*ξ) n) := by
      apply PiLp.ext
      intro i
      rfl
    dsimp only
    rw [h, inner_smul_right]

/-- The signed Fourier readback is exact on the entire real frequency axis
in every original angular mode, with the common physical offset support. -/
theorem areaEnclosureModeCauchyProfile_law {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) :
    ContDiff ℝ ∞ (areaEnclosureModeCauchyProfile b z j) ∧
    tsupport (areaEnclosureModeCauchyProfile b z j) ⊆ Icc (b-a) (b+a) ∧
    ∀ p, transform1 (areaEnclosureModeCauchyProfile b z j) p =
      areaEnclosureModeCauchyFrequency b z j p := by
  let L : AngularSection →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 j).comp angularAnalysis
  let q := areaEnclosureModeCauchyProfile b z j
  have hq : (fun s => (q s : ℂ)) = 𝓕⁻ (L ∘ frequencySection b z) := by
    funext s
    rw [← areaEnclosureCauchyModeFamily_apply hab z hQ hP s j]
    exact continuousLinearMap_fourierInv L (frequencySection_integrable b z) s
  have hReg := areaEnclosureCauchyModeFamily_regular hab z hQ hP
  have hSmooth : ContDiff ℝ ∞ q := by
    have he : q = fun s => (areaEnclosureCauchyModeFamily b z s j).re := by
      funext s
      rw [areaEnclosureCauchyModeFamily_apply hab z hQ hP]
      rfl
    rw [he]
    exact Complex.reCLM.contDiff.comp (((lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 j).restrictScalars ℝ).contDiff.comp hReg.1)
  have hSupp : tsupport q ⊆ Icc (b-a) (b+a) := by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    by_contra hn
    apply hs
    have hz := image_eq_zero_of_notMem_tsupport
      (f := areaEnclosureCauchyModeFamily b z) (fun h => hn (hReg.2 h))
    have he := areaEnclosureCauchyModeFamily_apply hab z hQ hP s j
    rw [hz, lp.coeFn_zero, Pi.zero_apply] at he
    exact Complex.ofReal_eq_zero.mp he.symm
  have hInt : Integrable q volume := hSmooth.continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hSupp)
  have hFinv : Integrable (𝓕⁻ (L ∘ frequencySection b z)) volume := by
    rw [← hq]
    exact Complex.ofRealCLM.integrable_comp hInt
  have hF : Integrable (𝓕 (L ∘ frequencySection b z)) volume := by
    have he : 𝓕 (L ∘ frequencySection b z) =
        (𝓕⁻ (L ∘ frequencySection b z)) ∘ fun ξ : ℝ => -ξ := by
      funext ξ
      rw [Function.comp_apply, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [he]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hFinv
  have hRead := (L.continuous.comp (frequencySection_continuous b z)).fourier_fourierInv_eq
    (L.integrable_comp (frequencySection_integrable b z)) hF
  refine ⟨hSmooth, hSupp, fun p => ?_⟩
  change transform1 q p = _
  rw [transform1_normalized_fourier hInt, hq, hRead]
  change angularAnalysis (frequencySection b z (p/(2*Real.pi))) j / _ = _
  rw [angularAnalysis_frequency]
  have hπ : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have hS : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_cancel₀ p hπ, mul_div_cancel_left₀ _ hS]

/-- The compact band lies strictly within the original physical
interval for each scalar or tensor mode. -/
theorem areaEnclosureModeCauchyProfile_support {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) : tsupport (areaEnclosureModeCauchyProfile b z j) ⊆ Ioo 0 (2*b) := by
  intro s hs
  have hm := (areaEnclosureModeCauchyProfile_law hab z hQ hP j).2.1 hs
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- On both signs of frequency, Fourier transformation commutes with the
literal solid-angle average in the original real Cartesian mode. -/
theorem areaEnclosureModeCauchyProfile_transform_integral {a b : ℝ} (hab : a < b)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) (p : ℝ) :
    transform1 (areaEnclosureModeCauchyProfile b z j) p =
      ∫ n : Angle, ∑ i, (angularFiber modes j n.val i : ℂ) *
        transform1 (areaEnclosureCauchyProfile b z n i) p ∂solid := by
  rw [(areaEnclosureModeCauchyProfile_law hab z hQ hP j).2.2,
    areaEnclosureModeCauchyFrequency, solidModeCoefficient]
  apply integral_congr_ae
  exact .of_forall fun n => by
    dsimp only
    rw [rowInner]
    apply Finset.sum_congr rfl
    intro i _
    rw [(areaEnclosureCauchyProfile_law hab z hQ hP n i).2.2]

/-- Each tensor mode has zero signed offset mean, with no correction
to the original Cauchy test. -/
theorem areaEnclosureModeCauchyProfile_tensorMean {a b : ℝ} (hab : a < b)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) (hj : j.type ≠ .scalar) :
    ∫ s, areaEnclosureModeCauchyProfile b z j s = 0 := by
  let q := areaEnclosureModeCauchyProfile b z j
  obtain ⟨hDiff, hSupp, hRead⟩ := areaEnclosureModeCauchyProfile_law hab z hQ hP j
  have hInt : Integrable q volume := hDiff.continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hSupp)
  have h : transform1 q 0 = 0 := by
    rw [hRead, areaEnclosureModeCauchyFrequency, solidModeCoefficient, ← integral_zero Angle ℂ]
    apply integral_congr_ae
    exact .of_forall fun n => by
      dsimp only
      rw [rowInner]
      apply Finset.sum_eq_zero
      intro i _
      cases i with
      | inl ij => simp [areaEnclosureTipCauchyFrequency, zero_smul,
          show fourierSlice z.2 0 (.inl ij) = 0 from areaEnclosureTensor_fourier_zero z.2 ij.1 ij.2]
      | inr u => simp [angularFiber, hj]
  rw [transform1_of_integrable hInt] at h
  simp only [neg_zero, zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_eq_zero.mp
    ((div_eq_zero_iff.mp h).resolve_right (Complex.ofReal_ne_zero.mpr (by positivity)))

/-- The original Cauchy amplitude as a point in the full Cartesian screen. -/
def areaEnclosureCauchyPoint {ℏ : ℝ} (hℏ : 0 < ℏ) (z : Label) : dialScreen :=
  dialScreenPoint (amplitude ℏ z) (amplitude_valid hℏ z)

/-- For the literal Cartesian Cauchy amplitude, the actual full-screen
coordinates are the physical chiral half-densities of the real profiles. -/
theorem areaEnclosureScreenCoordinates_cauchy {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates b (areaEnclosureCauchyPoint hℏ z) j : AreaRadialLp) :
      Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      fun p => (Real.sqrt (2 * p.val / ℏ) : ℂ) * transform1 (areaEnclosureModeCauchyProfile b z j) p.val := by
  let v := areaEnclosureCauchyPoint hℏ z
  have hv : frameRep (v : RealFrameAmbient) =ᵐ[volume] amplitude ℏ z :=
    frameRep_ampLp (amplitude_valid hℏ z)
  have htip : areaEnclosureTipChart b (frameRep (v : RealFrameAmbient)) =ᵐ[
      QG.Scalar.Evaporation.TerminalAngularTranslation.radialAngularMeasure]
      areaEnclosureTipChart b (amplitude ℏ z) := by
    filter_upwards [tip_pull_ae hv] with q hq
    simp only [tipChart_factor, packFrame, hq]
  filter_upwards [areaEnclosureScreenCoordinates_apply_ae b v j, ae_radius_section htip] with p hp hEq
  have hRead := (areaEnclosureModeCauchyProfile_law hab z hQ hP j).2.2 p.val
  change areaEnclosureScreenCoordinates b v j p = _
  rw [hp, hRead, areaEnclosureModeCauchyFrequency, solidModeCoefficient,
    solidModeCoefficient, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hEq] with n hn
  have hch : areaEnclosureTipChart b (amplitude ℏ z) (n, p) =
      (Real.sqrt (2 * p.val / ℏ) : ℂ) •
        WithLp.toLp 2 (areaEnclosureTipCauchyFrequency b z p.val n) := by
    apply PiLp.ext
    intro i
    exact areaEnclosureTipChart_cauchy ℏ b hℏ z (n, p) i
  rw [hn, hch, inner_smul_right]

end QG.Scalar.Laboratory
