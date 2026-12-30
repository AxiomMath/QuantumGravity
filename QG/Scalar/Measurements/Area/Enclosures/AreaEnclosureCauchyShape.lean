import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyModes
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTensorShape

/-! The literal real shape profile in the entire original mode space. -/

noncomputable section

open Filter Function MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped Classical ContDiff FourierTransform Interval SchwartzMap Topology

namespace QG.Scalar.Laboratory

open private transform1_sub_twice from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTensorShape
open private transform1_normalized_fourier from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyProfile
open private inverseFourierScale from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
open private tip_norm_sq_integral from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTipMomentum

/-- The real square-summable space over the entire original mode index. -/
abbrev AreaRealModes := lp (fun _ : ModeIndex => ℝ) 2

private abbrev ComplexModes := lp (fun _ : ModeIndex => ℂ) 2

private def modeMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ModeIndex → E →L[ℝ] F)
    (hL : ∀ j x, ‖L j x‖ ≤ ‖x‖) :
    lp (fun _ : ModeIndex => E) 2 →L[ℝ] lp (fun _ : ModeIndex => F) 2 :=
  let T : lp (fun _ : ModeIndex => E) 2 →ₗ[ℝ] lp (fun _ : ModeIndex => F) 2 :=
    { toFun := fun x => ⟨fun j => L j (x j), (lp.memℓp x).mono' (fun j => hL j (x j))⟩
      map_add' := fun x y => lp.ext (funext fun j => (L j).map_add (x j) (y j))
      map_smul' := fun c x => lp.ext (funext fun j => (L j).map_smul c (x j)) }
  T.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) (fun j => hL j (x j)))

private def realModes : ComplexModes →L[ℝ] AreaRealModes :=
  modeMap (fun _ => Complex.reCLM) (fun _ x => Complex.abs_re_le_norm x)

private def tensorModes : AreaRealModes →L[ℝ] AreaRealModes :=
  modeMap (fun j => if j.type = .scalar then 0 else ContinuousLinearMap.id ℝ ℝ)
    (fun j x => by by_cases h : j.type = .scalar <;> simp [h])

private def realCauchyModes (b : ℝ) (z : Label) (s : ℝ) : AreaRealModes :=
  realModes (areaEnclosureCauchyModeFamily b z s)

private theorem realCauchyModes_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (j : ModeIndex) :
    realCauchyModes b z s j = areaEnclosureModeCauchyProfile b z j s := by
  change (areaEnclosureCauchyModeFamily b z s j).re = _
  rw [areaEnclosureCauchyModeFamily_apply hab z hQ hP]
  rfl

private theorem tensorModes_apply (x : AreaRealModes) (j : ModeIndex) :
    tensorModes x j = if j.type = .scalar then 0 else x j := by
  change (if j.type = .scalar then 0 else ContinuousLinearMap.id ℝ ℝ) (x j) = _
  split <;> rfl

private def tensorCauchyModes (b : ℝ) (z : Label) (s : ℝ) : AreaRealModes :=
  tensorModes (realCauchyModes b z s)

private theorem tensorCauchyModes_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (j : ModeIndex) :
    tensorCauchyModes b z s j = if j.type = .scalar then 0 else areaEnclosureModeCauchyProfile b z j s := by
  rw [tensorCauchyModes, tensorModes_apply, realCauchyModes_apply hab z hQ hP]

private theorem realCauchyModes_smooth {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    ContDiff ℝ ∞ (realCauchyModes b z) :=
  realModes.contDiff.comp (areaEnclosureCauchyModeFamily_regular hab z hQ hP).1

private theorem tensorCauchyModes_smooth {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    ContDiff ℝ ∞ (tensorCauchyModes b z) :=
  tensorModes.contDiff.comp (realCauchyModes_smooth hab z hQ hP)

private theorem tsupport_clm_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (f : ℝ → E) :
    tsupport (L ∘ f) ⊆ tsupport f :=
  closure_mono (fun x hx hz => hx (by change L (f x) = 0; rw [hz, map_zero]))

private theorem realCauchyModes_support {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    tsupport (realCauchyModes b z) ⊆ Icc (b-a) (b+a) :=
  (tsupport_clm_subset realModes (areaEnclosureCauchyModeFamily b z)).trans
    (areaEnclosureCauchyModeFamily_regular hab z hQ hP).2

private theorem tensorCauchyModes_support {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    tsupport (tensorCauchyModes b z) ⊆ Icc (b-a) (b+a) :=
  (tsupport_clm_subset tensorModes (realCauchyModes b z)).trans (realCauchyModes_support hab z hQ hP)

private theorem tensorCauchyModes_mean {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    (∫ s, tensorCauchyModes b z s) = 0 := by
  have hInt : Integrable (tensorCauchyModes b z) volume :=
    (tensorCauchyModes_smooth hab z hQ hP).continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (tensorCauchyModes_support hab z hQ hP))
  apply lp.ext
  funext j
  let L := lp.evalCLM ℝ (fun _ : ModeIndex => ℝ) 2 j
  change L (∫ s, tensorCauchyModes b z s) = 0
  rw [← L.integral_comp_comm hInt]
  change (∫ s, tensorCauchyModes b z s j) = 0
  simp_rw [tensorCauchyModes_apply hab z hQ hP]
  by_cases hj : j.type = .scalar
  · simp [hj]
  · simpa only [ite_eq_right hj] using areaEnclosureModeCauchyProfile_tensorMean hab z hQ hP j hj

private def tensorCauchyPrimitive (b : ℝ) (z : Label) (s : ℝ) : AreaRealModes :=
  ∫ x in 0..s, tensorCauchyModes b z x

private theorem tensorCauchyPrimitive_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (j : ModeIndex) :
    tensorCauchyPrimitive b z s j =
      if j.type = .scalar then 0 else (∫ x in 0..s, areaEnclosureModeCauchyProfile b z j x) := by
  let L := lp.evalCLM ℝ (fun _ : ModeIndex => ℝ) 2 j
  change L (∫ x in 0..s, tensorCauchyModes b z x) = _
  rw [← L.intervalIntegral_comp_comm
    ((tensorCauchyModes_smooth hab z hQ hP).continuous.intervalIntegrable 0 s)]
  change (∫ x in 0..s, tensorCauchyModes b z x j) = _
  simp_rw [tensorCauchyModes_apply hab z hQ hP]
  by_cases hj : j.type = .scalar <;> simp [hj]

private theorem tensorCauchyPrimitive_smooth {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    ContDiff ℝ ∞ (tensorCauchyPrimitive b z) := by
  have hq := tensorCauchyModes_smooth hab z hQ hP
  have hDer (s : ℝ) : HasDerivAt (tensorCauchyPrimitive b z) (tensorCauchyModes b z s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable 0 s)
      hq.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hEq : deriv (tensorCauchyPrimitive b z) = tensorCauchyModes b z :=
    funext fun s => (hDer s).deriv
  have h : ContDiff ℝ (∞ + 1) (tensorCauchyPrimitive b z) :=
    contDiff_succ_iff_deriv.mpr ⟨fun s => (hDer s).differentiableAt, by simp, hEq.symm ▸ hq⟩
  simpa using h

private theorem tensorCauchyPrimitive_support {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    tsupport (tensorCauchyPrimitive b z) ⊆ Icc (b-a) (b+a) := by
  have hSupp := tensorCauchyModes_support hab z hQ hP
  have hl : 0 < b-a := sub_pos.mpr hab
  apply closure_minimal _ isClosed_Icc
  intro s hs
  by_contra hn
  apply hs
  change (∫ x in 0..s, tensorCauchyModes b z x) = 0
  by_cases hsl : s < b-a
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : AreaRealModes))]
    · exact intervalIntegral.integral_zero
    · intro x hx
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => ((max_lt hl hsl).not_ge ((hSupp h).1.trans hx.2))
  · have hsu : b+a < s := lt_of_not_ge fun h => hn ⟨le_of_not_gt hsl,h⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset, tensorCauchyModes_mean hab z hQ hP]
    intro x hx
    have h := hSupp (subset_tsupport _ hx)
    exact ⟨hl.trans_le h.1, h.2.trans hsu.le⟩

/-- Apply the installed tensor primitive correction to the two tensor
species, as one vector in the full real mode sum. -/
def areaEnclosureShapeModeFamily (b : ℝ) (z : Label) (s : ℝ) : AreaRealModes :=
  realCauchyModes b z s - (2/s) • tensorCauchyPrimitive b z s

/-- The shape in each mode is literally the installed `transformShape`. -/
theorem areaEnclosureShapeModeFamily_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (s : ℝ) (j : ModeIndex) :
    areaEnclosureShapeModeFamily b z s j = transformShape (areaEnclosureModeCauchyProfile b z) j s := by
  change realCauchyModes b z s j - (2/s) * tensorCauchyPrimitive b z s j = _
  rw [realCauchyModes_apply hab z hQ hP, tensorCauchyPrimitive_apply hab z hQ hP]
  by_cases hj : j.type = .scalar <;> simp [transformShape, tensorT, hj]

/-- Smoothness and common compact support hold in the full real
square-summable norm after the shape operation. -/
theorem areaEnclosureShapeModeFamily_regular {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    ContDiff ℝ ∞ (areaEnclosureShapeModeFamily b z) ∧
      tsupport (areaEnclosureShapeModeFamily b z) ⊆ Icc (b-a) (b+a) := by
  let K (s : ℝ) : AreaRealModes := (2/s) • tensorCauchyPrimitive b z s
  have hSupp := tensorCauchyPrimitive_support hab z hQ hP
  have hKS : tsupport K ⊆ tsupport (tensorCauchyPrimitive b z) :=
    tsupport_smul_subset_right (fun s : ℝ => 2/s) _
  have hK : ContDiff ℝ ∞ K := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    by_cases hs : s = 0
    · subst s
      have hN : (tsupport (tensorCauchyPrimitive b z))ᶜ ∈ 𝓝 (0 : ℝ) :=
        isClosed_closure.isOpen_compl.mem_nhds (fun h => (sub_pos.mpr hab).not_ge (hSupp h).1)
      apply (contDiffAt_const (c := (0 : AreaRealModes))).congr_of_eventuallyEq
      filter_upwards [hN] with s hs
      change (2/s) • tensorCauchyPrimitive b z s = (0 : AreaRealModes)
      rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]
    · exact (contDiffAt_const.div contDiffAt_id hs).smul
        (tensorCauchyPrimitive_smooth hab z hQ hP).contDiffAt
  exact ⟨(realCauchyModes_smooth hab z hQ hP).sub hK,
    (tsupport_sub (f := realCauchyModes b z) (g := K)).trans
      (union_subset (realCauchyModes_support hab z hQ hP) (hKS.trans hSupp))⟩

/-- Positive-frequency representation of the installed tensor shape. The
original scalar mode is left unchanged by this formula. -/
def areaEnclosureShapeFrequency (b : ℝ) (z : Label) (j : ModeIndex) (p : ℝ) : ℂ :=
  let f := areaEnclosureModeCauchyFrequency b z j
  if j.type = .scalar then f p else f p - 2 * ∫ v in Ioi p, f v / (v : ℂ)

/-- The installed real shape agrees with the literal upper-tail formula
at every strictly positive radial frequency and every original mode. -/
theorem areaEnclosureShapeFrequency_eq {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) {p : ℝ} (hp : 0 < p) :
    transform1 (transformShape (areaEnclosureModeCauchyProfile b z) j) p =
      areaEnclosureShapeFrequency b z j p := by
  obtain ⟨hq, hqS, hqF⟩ := areaEnclosureModeCauchyProfile_law hab z hQ hP j
  by_cases hj : j.type = .scalar
  · simpa only [transformShape, areaEnclosureShapeFrequency, ite_eq_left hj] using hqF p
  · let q := areaEnclosureModeCauchyProfile b z j
    let K (s : ℝ) := (∫ x in 0..s, q x)/s
    have hqC : HasCompactSupport q := isCompact_Icc.of_isClosed_subset isClosed_closure hqS
    have hTail := areaEnclosure_tensorShape_tail hq hqC
      (areaEnclosureModeCauchyProfile_support hab z hQ hP j)
      (areaEnclosureModeCauchyProfile_tensorMean hab z hQ hP j hj) hp
    change ContDiff ℝ ∞ K ∧ tsupport K ⊆ Ioo 0 (2*b) ∧ _ at hTail
    have hKC : HasCompactSupport K := isCompact_Icc.of_isClosed_subset isClosed_closure
      (hTail.2.1.trans Ioo_subset_Icc_self)
    have hShape : tensorT q = fun s => q s - 2*K s := by
      funext s
      simp only [tensorT,K,div_eq_mul_inv]
      ring
    rw [transformShape, areaEnclosureShapeFrequency, ite_eq_right hj, ite_eq_right hj, hShape,
      transform1_sub_twice (hq.continuous.integrable_of_hasCompactSupport hqC)
        (hTail.1.continuous.integrable_of_hasCompactSupport hKC), ← hTail.2.2, hqF]
    simp_rw [hqF]

/-- An upper support cutoff on the input positive-frequency coefficient
is retained by the tensor upper-tail operation. -/
theorem areaEnclosureShapeFrequency_upperCutoff (b : ℝ) (z : Label) (j : ModeIndex)
    (R : ℝ) (h : ∀ v > R, 0 < v → areaEnclosureModeCauchyFrequency b z j v = 0)
    {p : ℝ} (hp : R < p) (hp₀ : 0 < p) : areaEnclosureShapeFrequency b z j p = 0 := by
  unfold areaEnclosureShapeFrequency
  have hInt : (∫ v in Ioi p, areaEnclosureModeCauchyFrequency b z j v / (v : ℂ)) = 0 := by
    rw [← integral_zero ℝ ℂ]
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun v hv => by rw [h v (hp.trans hv) (hp₀.trans hv), zero_div]
  simp [h p hp hp₀, hInt]

private def complexModes : AreaRealModes →L[ℝ] ComplexModes :=
  modeMap (fun _ => Complex.ofRealCLM) (fun _ x => by simp [Complex.norm_real])

private def shapeSchwartz {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    𝓢(ℝ, ComplexModes) :=
  let h := areaEnclosureShapeModeFamily_regular hab z hQ hP
  let hc : HasCompactSupport (complexModes ∘ areaEnclosureShapeModeFamily b z) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      ((tsupport_clm_subset complexModes (areaEnclosureShapeModeFamily b z)).trans h.2)
  hc.toSchwartzMap (complexModes.contDiff.comp h.1)

private def shapeFourier {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    𝓢(ℝ, ComplexModes) :=
  (Real.sqrt (2*Real.pi) : ℂ)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ inverseFourierScale
      (SchwartzMap.fourierTransformCLM ℂ (shapeSchwartz hab z hQ hP))

private theorem shapeFourier_apply {a b : ℝ} (hab : a < b) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) (p : ℝ) :
    shapeFourier hab z hQ hP p j =
      transform1 (transformShape (areaEnclosureModeCauchyProfile b z) j) p := by
  let G := shapeSchwartz hab z hQ hP
  let R := lp.evalCLM ℝ (fun _ : ModeIndex => ℝ) 2 j
  let L := lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 j
  let q := areaEnclosureShapeModeFamily b z
  have hq := areaEnclosureShapeModeFamily_regular hab z hQ hP
  have hi : Integrable q := hq.1.continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hq.2)
  have hRead : R ∘ q = transformShape (areaEnclosureModeCauchyProfile b z) j :=
    funext fun s => areaEnclosureShapeModeFamily_apply hab z hQ hP s j
  have hGi (r : ℝ) :
      Integrable (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * r) * Complex.I) • G s) := by
    have hC : Continuous (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * r) * Complex.I)) := by
      fun_prop
    refine G.integrable.norm.mono' (hC.smul G.continuous).aestronglyMeasurable ?_
    exact ae_of_all _ fun s => by simp [norm_smul, Complex.norm_exp]
  rw [transform1_normalized_fourier (hRead ▸ R.integrable_comp hi)]
  change (Real.sqrt (2*Real.pi) : ℂ)⁻¹ *
    L ((𝓕 (G : ℝ → ComplexModes)) (inverseFourierScale p)) = _
  have hp : inverseFourierScale p = p/(2*Real.pi) := by
    change (2 * Real.pi)⁻¹ * p = p/(2*Real.pi)
    rw [div_eq_mul_inv, mul_comm]
  rw [hp, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    div_eq_mul_inv, mul_comm]
  apply congrArg (fun c : ℂ => c * (Real.sqrt (2*Real.pi) : ℂ)⁻¹)
  refine (L.integral_comp_comm (hGi (p/(2*Real.pi)))).symm.trans ?_
  apply integral_congr_ae
  exact ae_of_all _ fun s => by
    let c := Complex.exp (↑(-2 * Real.pi * s * (p/(2*Real.pi))) * Complex.I)
    change L (c • G s) = c * _
    refine (L.map_smul c (G s)).trans (congrArg (fun x : ℂ => c*x) ?_)
    exact congrArg (fun x : ℝ => (x : ℂ)) (areaEnclosureShapeModeFamily_apply hab z hQ hP s j)

private def shapeRadialFamily {a b : ℝ} (hab : a < b) (ℏ : ℝ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (p : ℝ) : ComplexModes :=
  (Real.sqrt (2*p/ℏ) : ℂ) • shapeFourier hab z hQ hP p

private theorem shapeRadialFamily_memLp {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    MemLp (fun p : Ioi (0 : ℝ) => shapeRadialFamily hab ℏ z hQ hP p.val) 2 areaRadialMeasure := by
  let F := shapeFourier hab z hQ hP
  let K := shapeRadialFamily hab ℏ z hQ hP
  have hK : Continuous K :=
    (show Continuous (fun p : ℝ => (Real.sqrt (2*p/ℏ) : ℂ)) by fun_prop).smul F.continuous
  have hSquare : Integrable (fun p => ‖K p‖^2) (volume.restrict (Ioi (0 : ℝ))) := by
    let M := SchwartzMap.seminorm ℝ 1 0 F
    refine ((F.integrable.norm.const_mul ((2/ℏ)*M)).integrableOn (s := Ioi (0 : ℝ))).mono'
      (hK.norm.pow 2).aestronglyMeasurable ?_
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine ae_of_all _ fun p hp => ?_
    have hp₀ : 0 < p := hp
    have hDecay : p * ‖F p‖ ≤ M := by
      simpa only [pow_one, Real.norm_of_nonneg hp₀.le] using F.norm_pow_mul_le_seminorm ℝ 1 p
    change ‖‖(Real.sqrt (2*p/ℏ) : ℂ) • F p‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*p/ℏ)]
    calc
      _ = ((2/ℏ) * ‖F p‖) * (p * ‖F p‖) := by ring
      _ ≤ ((2/ℏ) * ‖F p‖) * M := mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = _ := by ring
  have h := (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).2 hSquare
  rw [← map_comap_subtype_coe measurableSet_Ioi] at h
  exact h.comp_of_map measurable_subtype_coe.aemeasurable

private theorem shapeRadialMode_memLp (K : Ioi (0 : ℝ) → ComplexModes)
    (hK : MemLp K 2 areaRadialMeasure)
    (j : ModeIndex) : MemLp (fun p => K p j) 2 areaRadialMeasure := by
  let L := lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 j
  exact hK.mono (L.continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable)
    (ae_of_all _ fun p => lp.norm_apply_le_norm (by norm_num) (K p) j)

private theorem shapeRadialSum (K : Ioi (0 : ℝ) → ComplexModes)
    (hK : MemLp K 2 areaRadialMeasure) :
    Memℓp (fun j => (shapeRadialMode_memLp K hK j).toLp _) 2 := by
  have hSquare := hK.integrable_norm_pow (p := 2) (by decide)
  apply memℓp_gen' (C := ∫ p, ‖K p‖^2 ∂areaRadialMeasure)
  intro J
  have hNorm (j : ModeIndex) :
      ‖(shapeRadialMode_memLp K hK j).toLp _‖^2 = ∫ p, ‖K p j‖^2 ∂areaRadialMeasure := by
    rw [tip_norm_sq_integral]
    exact integral_congr_ae ((shapeRadialMode_memLp K hK j).coeFn_toLp.mono
      (fun _ h => congrArg (fun c : ℂ => ‖c‖^2) h))
  have hEach (j : ModeIndex) : Integrable (fun p => ‖K p j‖^2) areaRadialMeasure :=
    (shapeRadialMode_memLp K hK j).integrable_norm_pow (p := 2) (by decide)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc
    _ = ∑ j ∈ J, ∫ p, ‖K p j‖^2 ∂areaRadialMeasure :=
      Finset.sum_congr rfl (fun j _ => hNorm j)
    _ = ∫ p, ∑ j ∈ J, ‖K p j‖^2 ∂areaRadialMeasure :=
      (integral_finsetSum J (fun j _ => hEach j)).symm
    _ ≤ _ := by
      refine integral_mono (integrable_finsetSum J (fun j _ => hEach j)) hSquare ?_
      intro p
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ENNReal).toReal) (K p) J

/-- The full shaped vector with Lebesgue radial measure and the physical half-density. -/
def areaEnclosureShapeCoordinates {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    AreaScreenCoordinates :=
  let K := fun p : Ioi (0 : ℝ) => shapeRadialFamily hab ℏ z hQ hP p.val
  let hK := shapeRadialFamily_memLp hab hℏ z hQ hP
  ⟨fun j => (shapeRadialMode_memLp K hK j).toLp _, shapeRadialSum K hK⟩

/-- The shaped coordinate is the normalized Fourier transform of the installed shape. -/
theorem areaEnclosureShapeCoordinates_apply_ae {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (j : ModeIndex) :
    ((areaEnclosureShapeCoordinates hab hℏ z hQ hP j : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
      =ᵐ[areaRadialMeasure] fun p => (Real.sqrt (2*p.val/ℏ) : ℂ) *
        transform1 (transformShape (areaEnclosureModeCauchyProfile b z) j) p.val := by
  filter_upwards [(shapeRadialMode_memLp _ (shapeRadialFamily_memLp hab hℏ z hQ hP) j).coeFn_toLp]
    with p hp
  rw [show areaEnclosureShapeCoordinates hab hℏ z hQ hP j p =
      shapeRadialFamily hab ℏ z hQ hP p.val j from hp]
  change (Real.sqrt (2*p.val/ℏ) : ℂ) * shapeFourier hab z hQ hP p.val j = _
  rw [shapeFourier_apply hab z hQ hP]

/-- The shaped vector in the original physical Cartesian screen. -/
def areaEnclosureShapePoint {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a)) :
    dialScreen :=
  (areaEnclosureScreenCoordinates b).symm (areaEnclosureShapeCoordinates hab hℏ z hQ hP)

/-- Conjugate the physical spectral projection by the screen coordinates and
apply it to the shaped vector for every measurable momentum set. -/
theorem areaEnclosureShapePoint_mask {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (S : Set ℝ) (hS : MeasurableSet S) (j : ModeIndex) :
    ((areaEnclosureScreenCoordinates b
        (areaEnclosureScreenMomentum.P S (areaEnclosureShapePoint hab hℏ z hQ hP)) j :
          AreaRadialLp) : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      (((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' S).indicator (fun p =>
        (Real.sqrt (2*p.val/ℏ) : ℂ) * areaEnclosureShapeFrequency b z j p.val) := by
  have hMask := areaEnclosureScreenCoordinates_mask b (areaEnclosureShapePoint hab hℏ z hQ hP) S hS j
  rw [areaEnclosureShapePoint, LinearIsometryEquiv.apply_symm_apply] at hMask
  refine hMask.trans ?_
  filter_upwards [areaEnclosureShapeCoordinates_apply_ae hab hℏ z hQ hP j] with p hp
  rw [areaEnclosureShapeFrequency_eq hab z hQ hP j p.property] at hp
  by_cases hm : p ∈ ((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' S
  · simpa only [indicator_of_mem hm] using hp
  · simp only [indicator_of_notMem hm]

/-- When every original mode vanishes above the same frequency,
the physical projection onto the frequencies above it kills the shaped vector. -/
theorem areaEnclosureShapePoint_upperCutoff {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ) (z : Label)
    (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (R : ℝ) (h : ∀ j v, R < v → 0 < v → areaEnclosureModeCauchyFrequency b z j v = 0) :
    areaEnclosureScreenMomentum.P (Ioi R) (areaEnclosureShapePoint hab hℏ z hQ hP) = 0 := by
  apply (areaEnclosureScreenCoordinates b).injective
  rw [map_zero]
  apply lp.ext
  funext j
  apply Lp.ext
  change _ =ᵐ[areaRadialMeasure] ((0 : AreaRadialLp) : Ioi (0 : ℝ) → ℂ)
  refine (areaEnclosureShapePoint_mask hab hℏ z hQ hP (Ioi R) measurableSet_Ioi j).trans ?_
  refine (Filter.EventuallyEq.trans (g := (0 : Ioi (0 : ℝ) → ℂ))
    (ae_of_all _ (fun p => ?_)) (Lp.coeFn_zero _ _ _).symm)
  change _ = (0 : ℂ)
  by_cases hp : p ∈ ((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioi R
  · rw [indicator_of_mem hp,
      areaEnclosureShapeFrequency_upperCutoff b z j R (h j) hp p.property, mul_zero]
  · exact indicator_of_notMem hp _

/-- An upper momentum projection that annihilates the original Cauchy
vector also annihilates its shaped vector. -/
theorem areaEnclosureShapePoint_preservesUpperCutoff {a b ℏ : ℝ} (hab : a < b) (hℏ : 0 < ℏ)
    (z : Label) (hQ : SliceSupport z.1 (closedBall 0 a)) (hP : SliceSupport z.2 (closedBall 0 a))
    (R : ℝ) (hCut : areaEnclosureScreenMomentum.P (Ioi R) (areaEnclosureCauchyPoint hℏ z) = 0) :
    areaEnclosureScreenMomentum.P (Ioi R) (areaEnclosureShapePoint hab hℏ z hQ hP) = 0 := by
  apply areaEnclosureShapePoint_upperCutoff hab hℏ z hQ hP R
  intro j v hv hv₀
  let f := areaEnclosureModeCauchyFrequency b z j
  obtain ⟨hq, hqS, hqF⟩ := areaEnclosureModeCauchyProfile_law hab z hQ hP j
  obtain ⟨F, hF⟩ := transform1_schwartz hq
    (isCompact_Icc.of_isClosed_subset isClosed_closure hqS)
  have hFf : (F : ℝ → ℂ) = f := hF.trans (funext hqF)
  have hf : Continuous f := hFf ▸ F.continuous
  have hMask := areaEnclosureScreenCoordinates_mask b
    (areaEnclosureCauchyPoint hℏ z) (Ioi R) measurableSet_Ioi j
  rw [hCut, map_zero, lp.coeFn_zero, Pi.zero_apply] at hMask
  have hRad : ∀ᵐ p : Ioi (0 : ℝ) ∂areaRadialMeasure, R < p.val → f p.val = 0 := by
    filter_upwards [hMask, Lp.coeFn_zero ℂ 2 areaRadialMeasure,
      areaEnclosureScreenCoordinates_cauchy hab hℏ z hQ hP j] with p hm hz hc
    intro hp
    have hp₀ : 0 < p.val := p.property
    have hRoot : (Real.sqrt (2*p.val/ℏ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [indicator_of_mem (show p ∈ ((↑) : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioi R from hp),
      hz, hc, hqF] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left hRoot
  have hMap : ∀ᵐ p : ℝ ∂volume.restrict (Ioi (0 : ℝ)), R < p → f p = 0 := by
    rw [← map_comap_subtype_coe measurableSet_Ioi]
    have hMeas : MeasurableSet {p : ℝ | R < p → f p = 0} :=
      MeasurableSet.imp measurableSet_Ioi (hf.measurable (measurableSet_singleton 0))
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hMeas).2 hRad
  have hOpen : f =ᵐ[volume.restrict (Ioi R ∩ Ioi (0 : ℝ))] (0 : ℝ → ℂ) := by
    rw [← Measure.restrict_restrict measurableSet_Ioi]
    exact (ae_restrict_iff' measurableSet_Ioi).2 hMap
  exact Measure.eqOn_open_of_ae_eq hOpen (isOpen_Ioi.inter isOpen_Ioi)
    hf.continuousOn continuous_zero.continuousOn ⟨hv, hv₀⟩

end QG.Scalar.Laboratory
