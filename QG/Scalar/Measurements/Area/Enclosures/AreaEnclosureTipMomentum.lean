import QG.Scalar.Laboratory.Dials.DialOrderedBlocks
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBand
import QG.Spectral.Sectors

/-! The actual physical momentum cut in the tip-slice half-density coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open private dialScreen_valid dialScreen_rep from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private normAmp_freeFlight from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOldBand
open private polarPoint polarPoint_measurePreserving polar_weighted_measure
  radialDensity radialDensity_measurable from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

/-- Complex screen amplitudes with the same Cartesian components as the
physical one-particle amplitude. -/
abbrev areaEnclosureScreenHilbert : Hilbert := by
  let := (show IsClosed (dialScreen : Set RealFrameAmbient) from
    QG.Scalar.Fields.screen_closed).completeSpace_coe
  let : IsSeparable (volume : Measure Space3) := isSeparable_of_sigmaFinite volume
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology RealFrameAmbient := Lp.SecondCountableTopology
  let : TopologicalSpace.SeparableSpace dialScreen := Topology.IsEmbedding.subtypeVal.separableSpace
  exact ⟨dialScreen⟩

private def componentMap (i : Component) : areaEnclosureScreenHilbert.E →ₗ[ℂ]
    Lp ℂ 2 (volume : Measure Space3) :=
  ((PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).compLpₗ
    (p := 2) (μ := volume)).comp dialScreen.subtype

private theorem componentMap_ae (v : areaEnclosureScreenHilbert.E) (i : Component) :
    componentMap i v =ᵐ[volume] fun k => frameRep (v : RealFrameAmbient) k i :=
  ContinuousLinearMap.coeFn_compLp _ _

private theorem tip_norm_sq_integral {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure A} (u : Lp E 2 μ) :
    ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

private theorem componentMap_sum (v : areaEnclosureScreenHilbert.E) :
    HasSum (fun i => ‖componentMap i v‖^2) (‖v‖^2) := by
  have hv := dialScreen_valid v
  convert hasSum_fintype (fun i => ‖componentMap i v‖^2) using 1
  symm
  change ∑ i, ‖componentMap i v‖^2 = ‖(v : RealFrameAmbient)‖^2
  simp_rw [tip_norm_sq_integral]
  have hInt (i : Component) : Integrable (fun k => ‖frameRep (v : RealFrameAmbient) k i‖^2) :=
    ((hv.1 i).norm.integrable_sq)
  calc
    _ = ∑ i, ∫ k, ‖frameRep (v : RealFrameAmbient) k i‖^2 := by
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [componentMap_ae v i] with k hk
      rw [hk]
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => hInt i)]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      change (∑ i, ‖frameRep (v : RealFrameAmbient) k i‖ ^ 2) =
        ‖(v : RealFrameAmbient) k‖ ^ 2
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      rfl

/-- The original momentum is multiplication by the physical radius ‖k‖ on
the Cartesian screen. Its spectral projections are the original masks. -/
theorem areaEnclosureScreenMomentum_exists :
    ∃ P : Spectrum areaEnclosureScreenHilbert, ∀ s : Set ℝ, ∀ hs : MeasurableSet s,
      P.P s = dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) := by
  obtain ⟨P, hP⟩ := QG.Spectral.sectorSpectral
    (fun _ : Component => (volume : Measure Space3)) componentMap componentMap_sum
    (fun _ (k : Space3) => ‖k‖) (fun _ => (continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖))) (by
      intro s hs v
      let w := dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v
      refine ⟨w, fun i => ?_⟩
      filter_upwards [componentMap_ae v i, componentMap_ae w i,
        dialScreenMask_rep ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v] with k hv hw hk
      rw [hw, hv]
      by_cases hh : ‖k‖ ∈ s
      · rw [ite_eq_left hh, hk, indicator_of_mem (show k ∈ (fun k : Space3 => ‖k‖) ⁻¹' s from hh)]
      · rw [ite_eq_right hh, hk, indicator_of_notMem (show k ∉ (fun k : Space3 => ‖k‖) ⁻¹' s from hh)]; rfl)
  refine ⟨P, fun s hs => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  apply frameRep_ext
  let w := dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v
  have ht (i : Component) : ∀ᵐ k ∂volume,
      frameRep (P.P s v : RealFrameAmbient) k i = frameRep (w : RealFrameAmbient) k i := by
    filter_upwards [hP s hs v i, componentMap_ae (P.P s v) i, componentMap_ae w i,
      componentMap_ae v i, dialScreenMask_rep ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v] with k h hk hw hv hh
    rw [← hk, h, hv]
    change _ = frameRep (dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v : RealFrameAmbient) k i
    rw [hh]
    by_cases hk' : ‖k‖ ∈ s
    · rw [ite_eq_left hk', indicator_of_mem (show k ∈ (fun k : Space3 => ‖k‖) ⁻¹' s from hk')]
    · rw [ite_eq_right hk', indicator_of_notMem (show k ∉ (fun k : Space3 => ‖k‖) ⁻¹' s from hk')]; rfl
  filter_upwards [ae_all_iff.mpr ht] with k hk
  exact funext hk

/-- The momentum spectral resolution on the original Cartesian screen. -/
def areaEnclosureScreenMomentum : Spectrum areaEnclosureScreenHilbert :=
  Classical.choose areaEnclosureScreenMomentum_exists

theorem areaEnclosureScreenMomentum_mask (s : Set ℝ) (hs : MeasurableSet s) :
    areaEnclosureScreenMomentum.P s =
      dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) :=
  Classical.choose_spec areaEnclosureScreenMomentum_exists s hs

/-- The physical map after time shift to the tip slice. At radius p the
same amplitude is multiplied by -i p, as in Volume III. -/
def areaEnclosureTipChart (t : ℝ) (f : Amp) : RadialAngularProfile :=
  fun p => (-Complex.I) • radialHalfDensity (freeFlight t f) p

theorem areaEnclosureTipChart_apply (t : ℝ) (f : Amp) (p : Angle × Ioi (0 : ℝ)) (i : Component) :
    areaEnclosureTipChart t f p i =
      (-Complex.I * (p.2.val : ℂ)) * freeFlight t f (p.2.val • p.1.val) i := by
  change -Complex.I * ((p.2.val : ℂ) * freeFlight t f (p.2.val • p.1.val) i) = _
  rw [mul_assoc]

private theorem tip_polar_radius (p : Angle × Ioi (0 : ℝ)) : ‖polarPoint p‖ = p.2.val := by
  unfold polarPoint
  rw [norm_smul, Real.norm_of_nonneg p.2.property.le, mem_sphere_zero_iff_norm.mp p.1.property,
    mul_one]

/-- The signed-frequency expression for the book's plane-offset profile of a
real Cauchy pair at date `-b`, in each original Cartesian component. -/
def areaEnclosureTipCauchyFrequency (b : ℝ) (z : Label) (p : ℝ) (n : Angle) (i : Component) : ℂ :=
  (1/2 : ℂ) * Complex.exp (-Complex.I * ((b*p : ℝ) : ℂ)) *
    (fourierSlice z.2 (p • n.val) i - Complex.I * (p : ℂ) * fourierSlice z.1 (p • n.val) i)

/-- Its conjugate symmetry is that of a real profile on the signed offset axis. -/
theorem areaEnclosureTipCauchyFrequency_reflect (b : ℝ) (z : Label) (p : ℝ)
    (n : Angle) (i : Component) :
    conj (areaEnclosureTipCauchyFrequency b z (-p) n i) = areaEnclosureTipCauchyFrequency b z p n i := by
  have h (s : Slice) : conj (fourierSlice s (-(p • n.val)) i) = fourierSlice s (p • n.val) i :=
    congrFun (congrFun (fourierSlice_mate s) (p • n.val)) i
  simp only [areaEnclosureTipCauchyFrequency, neg_smul, mul_neg, Complex.ofReal_neg, map_mul,
    map_sub, map_neg, map_div₀, map_one, map_ofNat, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, h]
  ring_nf

/-- On the positive axis the actual tip chart gives the chiral half-density
of the same signed-frequency Cauchy expression with the book's normalization. -/
theorem areaEnclosureTipChart_cauchy (ℏ b : ℝ) (hℏ : 0 < ℏ) (z : Label)
    (q : Angle × Ioi (0 : ℝ)) (i : Component) :
    areaEnclosureTipChart b (amplitude ℏ z) q i =
      (Real.sqrt (2 * q.2.val / ℏ) : ℂ) * areaEnclosureTipCauchyFrequency b z q.2.val q.1 i := by
  let p : ℝ := q.2.val
  have hp : 0 < p := q.2.property
  have hr : ‖p • q.1.val‖ = p := tip_polar_radius q
  have hD : 0 < 2 * ℏ * p := by positivity
  have hE : 0 < 2 * p / ℏ := by positivity
  have hNorm : Real.sqrt (2 * p / ℏ) * Real.sqrt (2 * ℏ * p) = 2*p := by
    rw [← Real.sqrt_mul hE.le]
    have he : (2 * p / ℏ) * (2 * ℏ * p) = (2*p)^2 := by
      field_simp
    rw [he, Real.sqrt_sq (by positivity)]
  have hNormC := congrArg Complex.ofReal hNorm
  push_cast at hNormC
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [areaEnclosureTipChart_apply, freeFlight, amplitude, areaEnclosureTipCauchyFrequency]
  rw [show ‖q.2.val • q.1.val‖ = p from hr]
  let e := Complex.exp (-Complex.I * ((b*p : ℝ) : ℂ))
  let Q := fourierSlice z.1 (p • q.1.val) i
  let P := fourierSlice z.2 (p • q.1.val) i
  let D : ℂ := Real.sqrt (2 * ℏ * p)
  let E : ℂ := Real.sqrt (2 * p / ℏ)
  change (-Complex.I * (p : ℂ)) * (e * (((p : ℂ) * Q + Complex.I * P) / D)) =
    E * ((1/2 : ℂ) * e * (P - Complex.I * (p : ℂ) * Q))
  have hD₀ : D ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'
  have hDE : E * D = 2 * (p : ℂ) := hNormC
  rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hD₀]
  calc
    _ = (p : ℂ) * e * (P - Complex.I * (p : ℂ) * Q) := by
      linear_combination -(p : ℂ) * e * P * hI
    _ = _ := by linear_combination -e * (P - Complex.I * (p : ℂ) * Q) * hDE / 2

/-- The tip map retains the full norm in the original angular measure and
the unweighted positive radial Lebesgue measure. -/
theorem areaEnclosureTipChart_isometry (t : ℝ) {f : Amp} (hf : Amplitude f) :
    ∃ hz : MemLp (areaEnclosureTipChart t f) 2 radialAngularMeasure,
      ‖hz.toLp _‖ = normAmp f := by
  obtain ⟨hr, hn⟩ := radialHalfDensity_isometry (freeFlight_valid t hf)
  let hz : MemLp (areaEnclosureTipChart t f) 2 radialAngularMeasure := hr.const_smul (-Complex.I)
  refine ⟨hz, ?_⟩
  have he : hz.toLp _ = (-Complex.I) • hr.toLp _ := by
    apply Lp.ext
    filter_upwards [hz.coeFn_toLp, hr.coeFn_toLp, Lp.coeFn_smul (-Complex.I) (hr.toLp _)]
      with p h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂]
    rfl
  rw [he, norm_smul, norm_neg, Complex.norm_I, one_mul, hn, normAmp_freeFlight]

private theorem tip_polar_ac :
    radialAngularMeasure ≪ solid.prod (Measure.volumeIoiPow 2) := by
  rw [polar_weighted_measure]
  exact withDensity_absolutelyContinuous' radialDensity_measurable.aemeasurable
    (Eventually.of_forall fun p => (ENNReal.ofReal_pos.mpr (pow_pos p.2.property 2)).ne')

private theorem tip_phase_mask (t : ℝ) (f : Amp) (s : Set ℝ)
    (p : Angle × Ioi (0 : ℝ)) :
    areaEnclosureTipChart t (((fun k : Space3 => ‖k‖) ⁻¹' s).indicator f) p =
      ((fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s).indicator (areaEnclosureTipChart t f) p := by
  by_cases hp : p.2.val ∈ s
  · rw [indicator_of_mem (show p ∈ (fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s from hp)]
    ext i
    rw [areaEnclosureTipChart_apply, areaEnclosureTipChart_apply, freeFlight, freeFlight]
    have hm : p.2.val • p.1.val ∈ (fun k : Space3 => ‖k‖) ⁻¹' s := by
      change ‖polarPoint p‖ ∈ s
      simpa only [tip_polar_radius] using hp
    rw [indicator_of_mem hm]
  · rw [indicator_of_notMem (show p ∉ (fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s from hp)]
    ext i
    rw [areaEnclosureTipChart_apply, freeFlight]
    have hm : p.2.val • p.1.val ∉ (fun k : Space3 => ‖k‖) ⁻¹' s := by
      change ‖polarPoint p‖ ∉ s
      simpa only [tip_polar_radius] using hp
    rw [indicator_of_notMem hm]
    simp

/-- Every actual momentum projection is carried by the same tip map into
the radial indicator. No angular truncation occurs. -/
theorem areaEnclosureTipChart_momentum (P : Spectrum areaEnclosureScreenHilbert)
    (hP : ∀ s : Set ℝ, ∀ hs : MeasurableSet s,
      P.P s = dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs))
    (t : ℝ) (v : areaEnclosureScreenHilbert.E) (s : Set ℝ) (hs : MeasurableSet s) :
    areaEnclosureTipChart t (frameRep (P.P s v : RealFrameAmbient)) =ᵐ[radialAngularMeasure]
      ((fun q : Angle × Ioi (0 : ℝ) => q.2.val) ⁻¹' s).indicator
        (areaEnclosureTipChart t (frameRep (v : RealFrameAmbient))) := by
  have he := dialScreenMask_rep ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v
  have hp := tip_polar_ac.ae_eq
    (polarPoint_measurePreserving.quasiMeasurePreserving.ae_eq_comp he)
  rw [hP s hs]
  filter_upwards [hp] with p hp
  change frameRep (dialScreenMask ((continuous_norm.measurable : Measurable (fun k : Space3 => ‖k‖)) hs) v : RealFrameAmbient)
      (p.2.val • p.1.val) = _ at hp
  rw [← tip_phase_mask]
  ext i
  simp only [areaEnclosureTipChart_apply, freeFlight, hp, Function.comp_apply, polarPoint]

private theorem tip_lintegral_sq_norm {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {μ : Measure A} (f : Lp E 2 μ) :
    (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The actual scalar momentum law is the radial marginal of the squared
norm density in the original solid-angle and positive radial Lebesgue law. -/
theorem areaEnclosureScreenMomentum_law (t : ℝ) (v : areaEnclosureScreenHilbert.E) :
    areaEnclosureScreenMomentum.law v =
      Measure.map (fun q : Angle × Ioi (0 : ℝ) => q.2.val)
        (radialAngularMeasure.withDensity fun q =>
          ‖areaEnclosureTipChart t (frameRep (v : RealFrameAmbient)) q‖ₑ ^ (2 : ℝ)) := by
  ext s hs
  let cut := areaEnclosureScreenMomentum.P s v
  let μ := radialAngularMeasure
  let p : Angle × Ioi (0 : ℝ) → ℝ := fun q => q.2.val
  have hp : Measurable p := measurable_subtype_coe.comp measurable_snd
  let f := areaEnclosureTipChart t (frameRep (v : RealFrameAmbient))
  let g := areaEnclosureTipChart t (frameRep (cut : RealFrameAmbient))
  obtain ⟨hg, hgn⟩ := areaEnclosureTipChart_isometry t (dialScreen_valid cut)
  have hn : ‖hg.toLp g‖ = ‖cut‖ := by
    rw [hgn, ← ampLp_norm (dialScreen_valid cut), dialScreen_rep cut]
    rfl
  have he : areaEnclosureScreenMomentum.law v s = ENNReal.ofReal (‖cut‖^2) := by
    let := areaEnclosureScreenMomentum.finite v
    rw [← areaEnclosureScreenMomentum.mass v s hs, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change areaEnclosureScreenMomentum.law v s = (Measure.map p
    (μ.withDensity fun q => ‖f q‖ₑ ^ (2 : ℝ))) s
  rw [he, ← hn, ← tip_lintegral_sq_norm, Measure.map_apply hp hs,
    withDensity_apply _ (hp hs), ← lintegral_indicator (hp hs)]
  apply lintegral_congr_ae
  filter_upwards [hg.coeFn_toLp,
    areaEnclosureTipChart_momentum areaEnclosureScreenMomentum areaEnclosureScreenMomentum_mask t v s hs]
    with q hq hcut
  rw [hq]
  change g q = (p ⁻¹' s).indicator f q at hcut
  change ‖g q‖ₑ ^ (2 : ℝ) = (p ⁻¹' s).indicator (fun a => ‖f a‖ₑ ^ (2 : ℝ)) q
  rw [hcut]
  by_cases h : q ∈ p ⁻¹' s
  · simp only [indicator_of_mem h]
  · simp only [indicator_of_notMem h, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]

end QG.Scalar.Laboratory
