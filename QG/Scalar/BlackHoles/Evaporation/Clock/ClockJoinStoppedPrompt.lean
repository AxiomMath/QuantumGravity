import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedTimeTail
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveJoin

/-! The literal transmitted monopole on the original physical frequency
line and the comparison obtained by stopping the actual output crossing. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Boson
open QG.Scalar.Microscopic QG.Scalar.Scattering
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn
open scoped Classical ContDiff FourierTransform InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinStoppedPrompt

open ClockJoinStoppedTimeTail ClockJoinOldFlightMargin
open private scale scale_pos scale_quasi angularWave analysis_kernel from QG.Canonical.BlackHoles.OpticalFourier
open private length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private radialCoefficient_mode_positive from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveJoin
open private fubini_fibre_ae from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation

private theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
  {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable (I : QG.Canonical.BH.Inputs B) {R : ℝ} (hR : 0 < R)
  {q : ScalarModel.BH.Front.Fine} (hl : QG.Canonical.BH.valid B.clock.s q.1)

/-- The weighted first output of the literal aperture. The variable
`v` is the output crossing, and the incident sample is at the aperture
coordinate evaluated at that crossing. -/
def transmittedPrompt : Wave :=
  let l := q.1
  let pulse := Real.sqrt (M l * total l * prompt l) • QG.Canonical.BH.Front.pulse I.profile l q.2.2
  fun v => (QG.Canonical.Aperture.optics (I.released.optical l hl)
    (joinAge R l / M l) (QG.Canonical.OpticalFourier.synthesis pulse) v).1

theorem transmittedPrompt_memLp (hu : workingAge q.1 (joinAge R q.1)) :
    MemLp (transmittedPrompt I (R := R) hl) 2 volume :=
  (QG.Scalar.Barriers.aperture_optical_memLp _ ((I.released.lossless q.1 hl) _ hu).1
    (QG.Canonical.OpticalFourier.synthesis_memLp
      ((I.released.promptSquare q.1 hl q.2.2).const_smul _))).1

theorem travelling_eq_transmittedPrompt_radial (hu : workingAge q.1 (joinAge R q.1)) :
    travelling I R hR q hl =
      atJoin c R q.1 (radialMode (c := c) B.H (M q.1) monopole
        (frequencyCut {k | QG.Canonical.Aperture.chartBand q.1 k}
          (QG.Canonical.OpticalFourier.analysis (transmittedPrompt I (R := R) hl)))) := by
  rw [travelling_on I R hR hl hu]
  dsimp only
  rw [(I.released.row R hR q.1 hl q.2.2).flight.chart]
  rfl

include I hR hl in
theorem promptChartBand_measurable :
    MeasurableSet {k | QG.Canonical.Aperture.chartBand q.1 k} := by
  rw [← (I.released.row R hR q.1 hl q.2.2).flight.chart]
  exact (I.released.row R hR q.1 hl q.2.2).flight.bandMeasurable.2

include hl in
theorem promptMass_pos : 0 < M q.1 := by
  have hr : 0 < r q.1.1 := by unfold r; positivity
  have ht : 0 < total q.1 := (mul_pos (by norm_num : (0 : ℝ) < 0.45) hr).trans_le hl.2.1.1
  have hp : prompt q.1 ≤ (1 / 16 : ℝ) := min_le_right _ _
  exact mul_pos ht (by linarith)

theorem opticalAnalysis_ae_angularLineAnalysis {T : Wave} (hT : MemLp T 2 volume) :
    QG.Canonical.OpticalFourier.analysis T =ᵐ[volume] angularLineAnalysis (hT.toLp T) := by
  rw [QG.Canonical.OpticalFourier.analysis, dite_eq_left hT]
  let u : LineL2 := 𝓕⁻ (hT.toLp T)
  have h := lineDilation_ae (inv_pos.mpr scale_pos) u
  filter_upwards [h] with k hk
  change (Real.sqrt scale)⁻¹ • u (k / scale) = lineDilation (inv_pos.mpr scale_pos) u k
  rw [hk]
  simp only [Real.sqrt_inv, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv,
    mul_comm k]

theorem opticalAnalysis_ae_kernel {T : Wave} (hT : MemLp T 2 volume) (hInt : Integrable T) :
    QG.Canonical.OpticalFourier.analysis T =ᵐ[volume] fun k =>
      (Real.sqrt (2 * Real.pi))⁻¹ • ∫ v, cis (k * v) * T v := by
  rw [QG.Canonical.OpticalFourier.analysis, dite_eq_left hT]
  filter_upwards [scale_quasi.ae (fourierInv_Lp_ae hInt hT)] with k hk
  change (Real.sqrt scale)⁻¹ • (𝓕⁻ (hT.toLp T) : LineL2) (k / scale) = _
  rw [show (𝓕⁻ (hT.toLp T) : LineL2) (k / scale) = (𝓕⁻ T) (k / scale) from hk,
    analysis_kernel]
  rfl

/-- Only the actual aperture output is restricted. -/
def stoppedTransmission (s : IdleLaw.Setting) (T : Wave) : Wave :=
  (stoppedCrossingWindow s).indicator T

theorem stoppedTransmission_memLp (s : IdleLaw.Setting) {T : Wave} (hT : MemLp T 2 volume) :
    MemLp (stoppedTransmission s T) 2 volume :=
  hT.indicator measurableSet_Icc.nullMeasurableSet

theorem stoppedTransmission_integrable (s : IdleLaw.Setting) {T : Wave} (hT : MemLp T 2 volume) :
    Integrable (stoppedTransmission s T) := by
  rw [stoppedTransmission, stoppedCrossingWindow, integrable_indicator_iff measurableSet_Icc]
  exact hT.locallyIntegrable (by norm_num) |>.integrableOn_isCompact isCompact_Icc

/-- Physical-frequency spectrum with the radial Jacobian and both
join phases. A smooth mask, when needed, is specified independently. -/
def joinedLine (m u X : ℝ) (χ g : Wave) : Wave :=
  fun k => cis (-(X * k)) * cis (-(u * k)) * ((Real.sqrt m : ℂ) * (χ k * g (m * k)))

/-- The stopped phase integral for each output crossing in the retained
window. The frequency variable is in physical units. -/
def crossingIntegral (s : IdleLaw.Setting) (T : Wave) : Wave :=
  fun k => (Real.sqrt (2 * Real.pi))⁻¹ •
    ∫ v in stoppedCrossingWindow s, cis (-(stoppedCenter s v * k)) * T v

theorem joinedLine_stopped_kernel (s : IdleLaw.Setting) {T : Wave}
    (hT : MemLp T 2 volume) (X : ℝ) (χ : Wave) :
    joinedLine (M (tag s)) (opens s) X χ
        (QG.Canonical.OpticalFourier.analysis (stoppedTransmission s T)) =ᵐ[volume]
      fun k => cis (-(X * k)) * ((Real.sqrt (M (tag s)) : ℂ) * χ k *
        crossingIntegral s T k) := by
  let m := M (tag s)
  by_cases hm : m = 0
  · exact ae_of_all _ (fun k => by simp [joinedLine, show M (tag s) = 0 from hm])
  have he := opticalAnalysis_ae_kernel (stoppedTransmission_memLp s hT)
      (stoppedTransmission_integrable s hT)
  have hScaled := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hm).ae he
  filter_upwards [hScaled] with k hk
  change QG.Canonical.OpticalFourier.analysis (stoppedTransmission s T) (m * k) =
    (Real.sqrt (2 * Real.pi))⁻¹ • ∫ v, cis ((m * k) * v) * stoppedTransmission s T v at hk
  have hTInt : (∫ v, cis ((m * k) * v) * stoppedTransmission s T v) =
      ∫ v in stoppedCrossingWindow s, cis ((m * k) * v) * T v := by
    have hw : MeasurableSet (stoppedCrossingWindow s) := measurableSet_Icc
    rw [← integral_indicator hw]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      by_cases hv : v ∈ stoppedCrossingWindow s <;> simp [stoppedTransmission, hv]
  have hPhase : (∫ v in stoppedCrossingWindow s,
      cis (-(stoppedCenter s v * k)) * T v) =
      cis (-(opens s * k)) * ∫ v in stoppedCrossingWindow s, cis ((m * k) * v) * T v := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    change cis (-(stoppedCenter s v * k)) * T v = _
    rw [show -(stoppedCenter s v * k) = -(opens s * k) + m * k * v by
      unfold stoppedCenter m
      ring, cis_add, mul_assoc]
  dsimp only [joinedLine, crossingIntegral]
  rw [hk, hTInt, hPhase]
  simp only [Complex.real_smul]
  ring


private theorem atJoin_radial_memLp (c : Constants) (R : ℝ) (l : Tag)
    (H : Harmonics) {m : ℝ} (hm : 0 < m) (a : Component)
    {g : Wave} (hg : MemLp g 2 volume) :
    MemLp (fun k => atJoin c R l (radialMode (c := c) H m monopole g) k a) 2 volume := by
  have hL : 0 < length c m := mul_pos hm (length_pos c)
  have hMode := (dilate_valid hL (QG.Scalar.Barriers.aperture_mode_valid H monopole hg)).1 a
  let phase := fun k : Space3 => cis (-(⟪centre l, c.length • k⟫_ℝ + joinAge R l * frequency c k))
  have hPhase : Measurable phase := by
    apply continuous_cis.measurable.comp
    unfold frequency
    fun_prop
  have hBound : MemLp phase ⊤ volume := memLp_top_of_bound hPhase.aestronglyMeasurable 1
    (ae_of_all _ fun k => (Complex.norm_exp_I_mul_ofReal _).le)
  exact (hBound.mul (r := 2) hMode).ae_eq (ae_of_all _ fun k => (atJoin_phase c R l _ k a).symm)

private theorem ae_on_positive_polar {P : Space3 → Prop}
    (h : ∀ᵐ k ∂(volume : Measure Space3), P k) :
    ∀ᵐ p ∂(RadialMeasure), 0 < p.2 → P (p.2 • p.1.val) := by
  obtain ⟨N, hsub, hN, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hGood : ∀ᵐ k ∂(volume : Measure Space3), k ∈ Nᶜ := ae_iff.mpr (by simpa using hz)
  apply ((ae_momentum_radial_iff hN.compl).mp hGood).mono
  exact fun _ hp ht => by
    by_contra hn
    exact hp ht (hsub hn)

private theorem joinedRadial_fibre (c : Constants) (R : ℝ) (l : Tag)
    (H : Harmonics) {m : ℝ} (hm : 0 < m) (a : Component)
    {g : Wave} (hg : MemLp g 2 volume) :
    ∀ᵐ direction ∂solid, ∀ᵐ k ∂volume,
      physicalLineFibre c ((atJoin_radial_memLp c R l H hm a hg).toLp _) direction k =
        (angularFiber H monopole direction.val a : ℂ) *
          joinedLine m (joinAge R l) (⟪centre l, direction.val⟫_ℝ)
            ((Ioi (0 : ℝ)).indicator (fun _ => 1)) g k := by
  let L := length c m
  have hL : 0 < L := mul_pos hm (length_pos c)
  let amp := atJoin c R l (radialMode (c := c) H m monopole g)
  let u : CartesianCoefficients := (atJoin_radial_memLp c R l H hm a hg).toLp _
  have hRaw := ae_on_positive_polar (atJoin_radial_memLp c R l H hm a hg).coeFn_toLp
  have hRad : ∀ᵐ p ∂(RadialMeasure), radialChart u p =
      if 0 < p.2 then
        cis (-(⟪centre l, c.length • (p.2 • p.1.val)⟫_ℝ +
          joinAge R l * frequency c (p.2 • p.1.val))) *
          ((angularFiber H monopole p.1.val a : ℂ) * ((Real.sqrt L : ℂ) * g (L * p.2)))
      else 0 := by
    filter_upwards [radialChart_ae u, hRaw] with p hp he
    rw [hp]
    by_cases ht : 0 < p.2
    · have he' : u (p.2 • p.1.val) = amp (p.2 • p.1.val) a := he ht
      simp only [radialCoefficient, ht, ite_true]
      rw [he', show amp = atJoin c R l (radialMode (c := c) H m monopole g) from rfl,
        atJoin_phase, ← mul_left_comm]
      have hMode := radialCoefficient_mode_positive H monopole a hL g p ht
      simpa only [radialMode, L, radialCoefficient, ht, ite_true] using
        congrArg (cis (-(⟪centre l, c.length • (p.2 • p.1.val)⟫_ℝ +
          joinAge R l * frequency c (p.2 • p.1.val))) * ·) hMode
    · simp [radialCoefficient, ht]
  filter_upwards [fubini_fibre_ae u, Measure.ae_ae_of_ae_prod hRad] with direction hF hR
  let z := radialFubini solid (radialChart u) direction
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_pos.mpr (length_pos c)).ne'
  filter_upwards [lineDilation_symm_ae (length_pos c) z, hscale.ae (hF.trans hR)]
    with k hk hs
  change (lineDilation (length_pos c)).symm z k = _
  rw [hk]
  change z (c.length⁻¹ * k) = _ at hs
  simp only [hs, smul_eq_mul]
  have hsign : 0 < c.length⁻¹ * k ↔ 0 < k :=
    mul_pos_iff_of_pos_left (inv_pos.mpr (length_pos c))
  by_cases ht : 0 < k
  · rw [ite_eq_left (hsign.mpr ht)]
    have hsc : c.length * (c.length⁻¹ * k) = k := by
      rw [← mul_assoc, mul_inv_cancel₀ (length_pos c).ne', one_mul]
    have hfreq : frequency c ((c.length⁻¹ * k) • direction.val) = k := by
      rw [frequency, norm_smul, Real.norm_of_nonneg (hsign.mpr ht).le,
        mem_sphere_zero_iff_norm.mp direction.property, mul_one, hsc]
    have hsqrt : Real.sqrt c.length⁻¹ * Real.sqrt L = Real.sqrt m := by
      rw [← Real.sqrt_mul (inv_pos.mpr (length_pos c)).le]
      congr 1
      unfold L length
      rw [mul_comm m, ← mul_assoc, inv_mul_cancel₀ (length_pos c).ne', one_mul]
    have harg : L * (c.length⁻¹ * k) = m * k := by
      unfold L length
      rw [mul_assoc, hsc]
    simp only [joinedLine, indicator_of_mem (show k ∈ Ioi (0 : ℝ) from ht), one_mul]
    rw [hfreq, smul_smul, hsc, real_inner_smul_right, add_comm, neg_add, cis_add, harg]
    have hsqrt' : (Real.sqrt c.length⁻¹ : ℂ) * Real.sqrt L = Real.sqrt m := by
      rw [← Complex.ofReal_mul, hsqrt]
    rw [← hsqrt']
    ring
  · simp [joinedLine, hsign, ht]

theorem travelling_memLp_component (hu : workingAge q.1 (joinAge R q.1)) (a : Component) :
    MemLp (fun k => travelling I R hR q hl k a) 2 volume := by
  rw [travelling_eq_transmittedPrompt_radial I hR hl hu]
  apply atJoin_radial_memLp c R q.1 B.H (promptMass_pos hl) a
  exact (QG.Canonical.OpticalFourier.analysis_memLp (transmittedPrompt_memLp I hl hu)).indicator
    (promptChartBand_measurable I hR hl).nullMeasurableSet

/-- The literal sharp chart mask in physical frequency units, including
the zero extension of the polar chart. -/
def promptMask (l : Tag) : Wave :=
  {k | 0 < k ∧ QG.Canonical.Aperture.chartBand l (M l * k)}.indicator (fun _ => 1)

/-- The original Cartesian monopole, on its actual inverse-dilated
physical fibres on solid angle times frequency Lebesgue measure. -/
theorem travelling_physicalLineFibre_ae (hu : workingAge q.1 (joinAge R q.1)) (a : Component) :
    ∀ᵐ direction ∂solid, ∀ᵐ k ∂volume,
      physicalLineFibre c ((travelling_memLp_component I hR hl hu a).toLp _) direction k =
        (angularFiber B.H monopole direction.val a : ℂ) *
          joinedLine (M q.1) (joinAge R q.1) (⟪centre q.1, direction.val⟫_ℝ)
            (promptMask q.1)
            (QG.Canonical.OpticalFourier.analysis (transmittedPrompt I (R := R) hl)) k := by
  let T := transmittedPrompt I (R := R) hl
  let g := frequencyCut {k | QG.Canonical.Aperture.chartBand q.1 k}
    (QG.Canonical.OpticalFourier.analysis T)
  have hg : MemLp g 2 volume :=
    (QG.Canonical.OpticalFourier.analysis_memLp (transmittedPrompt_memLp I hl hu)).indicator
      (promptChartBand_measurable I hR hl).nullMeasurableSet
  have he : (travelling_memLp_component I hR hl hu a).toLp _ =
      (atJoin_radial_memLp c R q.1 B.H (promptMass_pos hl) a hg).toLp _ := by
    apply Lp.ext
    refine ((travelling_memLp_component I hR hl hu a).coeFn_toLp.trans
      ((EventuallyEq.of_eq (congrArg (fun A : Amp => fun k => A k a)
        (travelling_eq_transmittedPrompt_radial I hR hl hu))).trans ?_))
    exact (atJoin_radial_memLp c R q.1 B.H (promptMass_pos hl) a hg).coeFn_toLp.symm
  rw [he]
  filter_upwards [joinedRadial_fibre c R q.1 B.H (promptMass_pos hl) a hg] with direction hdirection
  filter_upwards [hdirection] with k hk
  rw [hk]
  by_cases hp : 0 < k <;> by_cases hb : QG.Canonical.Aperture.chartBand q.1 (M q.1 * k) <;>
    simp [joinedLine, promptMask, g, T, frequencyCut, hp, hb]


theorem promptMask_measurable (l : Tag)
    (hl : MeasurableSet {k | QG.Canonical.Aperture.chartBand l k}) :
    Measurable (promptMask l) :=
  measurable_const.indicator (measurableSet_Ioi.inter
    (hl.preimage (measurable_const.mul measurable_id)))

theorem promptMask_bound (l : Tag) (k : ℝ) : ‖promptMask l k‖ ≤ 1 := by
  by_cases hk : 0 < k ∧ QG.Canonical.Aperture.chartBand l (M l * k) <;>
    simp [promptMask, hk]

private theorem lineTaper_norm_le {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    (z : LineL2) : ‖lineTaper hχ hχ₁ z‖ ≤ ‖z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lineTaper_ae hχ hχ₁ z] with k hk
  rw [hk, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ k)

private theorem lineDate_norm_le (b : ℝ) (z : LineL2) : ‖lineDate b z‖ ≤ ‖z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lineDate_ae b z] with k hk
  rw [hk, norm_mul, show ‖cis (-b * k)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

private theorem joinedLine_operator_ae {m : ℝ} (hm : 0 < m) (u X : ℝ)
    {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    {T : Wave} (hT : MemLp T 2 volume) :
    lineDate (X + u) (lineTaper hχ hχ₁ (lineDilation hm (angularLineAnalysis (hT.toLp T))))
      =ᵐ[volume] joinedLine m u X χ (QG.Canonical.OpticalFourier.analysis T) := by
  let z := angularLineAnalysis (hT.toLp T)
  let v := lineDilation hm z
  filter_upwards [lineDate_ae (X + u) (lineTaper hχ hχ₁ v), lineTaper_ae hχ hχ₁ v,
    lineDilation_ae hm z, (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hm.ne').ae
      (opticalAnalysis_ae_angularLineAnalysis hT)] with k h₁ h₂ h₃ h₄
  change QG.Canonical.OpticalFourier.analysis T (m * k) = z (m * k) at h₄
  rw [h₁, h₂, h₃, ← h₄, joinedLine,
    show -(X + u) * k = -(X * k) + -(u * k) by ring, cis_add]
  ring

/-- The stopped spectrum before the join, in physical frequency units.
It is an isometric image of the literal windowed transmission. -/
def stoppedSpectrum (s : IdleLaw.Setting) {m : ℝ} (hm : 0 < m) {T : Wave}
    (hT : MemLp T 2 volume) : LineL2 :=
  lineDilation hm (angularLineAnalysis ((stoppedTransmission_memLp s hT).toLp _))

/-- The coherent stopped reference on an original physical frequency
fibre, with the actual monopole angular factor and the two join phases. -/
def stoppedPromptFibre (H : Harmonics) (s : IdleLaw.Setting)
    (l : Tag) (R : ℝ) (a : Component) (direction : Angle) {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (hm : 0 < M l) {T : Wave}
    (hT : MemLp T 2 volume) : LineL2 :=
  (angularFiber H monopole direction.val a : ℂ) •
    lineDate (⟪centre l, direction.val⟫_ℝ + joinAge R l)
      (lineTaper hχ hχ₁ (stoppedSpectrum s hm hT))

theorem stoppedPromptFibre_ae (H : Harmonics) (s : IdleLaw.Setting)
    (l : Tag) (R : ℝ) (a : Component) (direction : Angle) {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (hm : 0 < M l) {T : Wave}
    (hT : MemLp T 2 volume) (hAge : joinAge R l = opens s) (hMass : M l = M (tag s)) :
    stoppedPromptFibre H s l R a direction hχ hχ₁ hm hT =ᵐ[volume]
      fun k => (angularFiber H monopole direction.val a : ℂ) *
        (cis (-(⟪centre l, direction.val⟫_ℝ * k)) * ((Real.sqrt (M (tag s)) : ℂ) * χ k *
          crossingIntegral s T k)) := by
  unfold stoppedPromptFibre stoppedSpectrum
  have hK : joinedLine (M l) (joinAge R l) (⟪centre l, direction.val⟫_ℝ) χ
        (QG.Canonical.OpticalFourier.analysis (stoppedTransmission s T)) =ᵐ[volume]
      fun k => cis (-(⟪centre l, direction.val⟫_ℝ * k)) *
        ((Real.sqrt (M (tag s)) : ℂ) * χ k * crossingIntegral s T k) := by
    simpa only [hAge, hMass] using
      joinedLine_stopped_kernel s hT (⟪centre l, direction.val⟫_ℝ) χ
  filter_upwards [Lp.coeFn_smul (angularFiber H monopole direction.val a : ℂ)
      (lineDate (⟪centre l, direction.val⟫_ℝ + joinAge R l)
        (lineTaper hχ hχ₁ (lineDilation hm
          (angularLineAnalysis ((stoppedTransmission_memLp s hT).toLp _))))),
    (joinedLine_operator_ae hm (joinAge R l) (⟪centre l, direction.val⟫_ℝ) hχ hχ₁
      (stoppedTransmission_memLp s hT)).trans hK] with k h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, h₂]

/-- The exact old monopole differs from the stopped synthesis by the
output transmission outside the window and by the change of mask.
Both prices are in the original Lebesgue L² norm. -/
theorem travelling_stoppedPromptFibre_norm_le
    (hu : workingAge q.1 (joinAge R q.1)) (s : IdleLaw.Setting)
    (a : Component) {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) :
    let T := transmittedPrompt I (R := R) hl
    let hT := transmittedPrompt_memLp I hl hu
    let hm := promptMass_pos hl
    let G := stoppedSpectrum s hm hT
    let C := lineTaper (promptMask_measurable q.1 (promptChartBand_measurable I hR hl))
      (promptMask_bound q.1)
    let D := lineTaper hχ hχ₁
    ∀ᵐ direction ∂solid,
      ‖physicalLineFibre c ((travelling_memLp_component I hR hl hu a).toLp _) direction -
        stoppedPromptFibre B.H s q.1 R a direction hχ hχ₁ hm hT‖ ≤
          |angularFiber B.H monopole direction.val a| *
            (‖hT.toLp T - (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)‖ +
              ‖C G - D G‖) := by
  dsimp only
  let T := transmittedPrompt I (R := R) hl
  let hT := transmittedPrompt_memLp I hl hu
  let hm := promptMass_pos hl
  let z := hT.toLp T
  let v := (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)
  let U := (angularLineAnalysis.trans (lineDilation hm))
  let G := U v
  let ha := promptMask_measurable q.1 (promptChartBand_measurable I hR hl)
  let hb := promptMask_bound q.1
  let C := lineTaper ha hb
  let D := lineTaper hχ hχ₁
  filter_upwards [travelling_physicalLineFibre_ae I hR hl hu a] with direction hdir
  let X := ⟪centre q.1, direction.val⟫_ℝ
  let P := lineDate (X + joinAge R q.1)
  let A := (angularFiber B.H monopole direction.val a : ℂ)
  have he : physicalLineFibre c ((travelling_memLp_component I hR hl hu a).toLp _) direction =
      A • P (C (U z)) := by
    apply Lp.ext
    filter_upwards [hdir, Lp.coeFn_smul A (P (C (U z))),
      joinedLine_operator_ae hm (joinAge R q.1) X ha hb hT] with k h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul]
    exact congrArg (A * ·) h₃.symm
  change ‖physicalLineFibre c ((travelling_memLp_component I hR hl hu a).toLp _) direction -
    A • P (D G)‖ ≤ |angularFiber B.H monopole direction.val a| * (‖z - v‖ + ‖C G - D G‖)
  rw [he, ← smul_sub, ← map_sub, norm_smul]
  change ‖A‖ * ‖P (C (U z) - D G)‖ ≤
    |angularFiber B.H monopole direction.val a| * (‖z - v‖ + ‖C G - D G‖)
  rw [Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (lineDate_norm_le _ _).trans ?_
  rw [show C (U z) - D G = C (U z - G) + (C G - D G) by rw [map_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (lineTaper_norm_le ha hb _).trans_eq ?_
  change ‖U z - U v‖ = ‖z - v‖
  rw [← map_sub, U.norm_map]


open ClockJoinIndexedTimeTail (taperedEnvelope)
open TerminalRadialPacketTail (derivativeL1 Bplus_modulated Bplus_weight_norm_le)
open private taperedEnvelope_smooth_compact from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinIndexedTimeTail
open private Bplus_continuous from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

/-- The physical time reference after the actual opening taper, with
the angular coefficient and the common spatial shift factored out. -/
def stoppedPromptTime (s : IdleLaw.Setting) (χ T : Wave) : Wave :=
  fun t => Bplus (fun k => taperedEnvelope s χ k * crossingIntegral s T k) t

/-- The reference is a continuous superposition of the sealed stopped
time rows, weighted by the actual aperture output in the crossing window. -/
theorem stoppedPromptTime_eq_integral (s : IdleLaw.Setting) {χ T : Wave}
    (hT : MemLp T 2 volume) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    stoppedPromptTime s χ T t = (Real.sqrt (2 * Real.pi))⁻¹ •
      ∫ v in stoppedCrossingWindow s, stoppedTimeRow s χ v t * T v := by
  let E := taperedEnvelope s χ
  let μ := (volume : Measure ℝ).restrict (stoppedCrossingWindow s)
  let N := (Real.sqrt (2 * Real.pi) : ℂ)
  let K (k v : ℝ) := cis ((t - stoppedCenter s v) * k) * (E k * T v)
  obtain ⟨hSmooth, hSupport⟩ := taperedEnvelope_smooth_compact s hχ
  have hE : Integrable E volume := hSmooth.continuous.integrable_of_hasCompactSupport hSupport
  have hV : Integrable T μ := by
    have hw : MeasurableSet (stoppedCrossingWindow s) := measurableSet_Icc
    exact (integrable_indicator_iff hw).mp (stoppedTransmission_integrable s hT)
  have hPhase : Continuous (fun p : ℝ × ℝ => cis ((t - stoppedCenter s p.2) * p.1)) := by
    apply continuous_cis.comp
    unfold stoppedCenter
    fun_prop
  have hK : Integrable (Function.uncurry K) (volume.prod μ) := by
    refine (hE.norm.mul_prod hV.norm).mono
      (hPhase.measurable.aestronglyMeasurable.mul
        (hE.aestronglyMeasurable.comp_fst.mul hV.aestronglyMeasurable.comp_snd)) ?_
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg (E p.1)) (norm_nonneg (T p.2)))]
    change ‖cis ((t - stoppedCenter s p.2) * p.1) * (E p.1 * T p.2)‖ ≤ ‖E p.1‖ * ‖T p.2‖
    rw [norm_mul, show ‖cis ((t - stoppedCenter s p.2) * p.1)‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul, norm_mul]
  have hLeft (k : ℝ) : cis (t * k) * (E k * crossingIntegral s T k) =
      N⁻¹ * ∫ v, K k v ∂μ := by
    unfold crossingIntegral
    rw [Complex.real_smul, Complex.ofReal_inv]
    let F := fun v => cis (-(stoppedCenter s v * k)) * T v
    change cis (t * k) * (E k * (N⁻¹ * ∫ v, F v ∂μ)) = _
    calc
      _ = N⁻¹ * ((cis (t * k) * E k) * ∫ v, F v ∂μ) := by ring
      _ = _ := by
        congr 1
        rw [← integral_const_mul]
        apply integral_congr_ae
        refine ae_of_all _ fun v => ?_
        change (cis (t * k) * E k) * (cis (-(stoppedCenter s v * k)) * T v) = _
        dsimp only [K]
        rw [show (t - stoppedCenter s v) * k = t * k + -(stoppedCenter s v * k) by ring, cis_add]
        ring
  have hRight (v : ℝ) : (∫ k, K k v) / N = stoppedTimeRow s χ v t * T v := by
    unfold stoppedTimeRow ClockJoinIndexedTimeTail.indexedTimeRow Bplus
    change (∫ k, cis ((t - stoppedCenter s v) * k) * (E k * T v)) / N =
      ((∫ k, cis ((t - stoppedCenter s v) * k) * E k) / N) * T v
    simp_rw [← mul_assoc (cis _)]
    rw [integral_mul_const]
    ring
  change ((∫ k, cis (t * k) * (E k * crossingIntegral s T k)) / N) =
    (Real.sqrt (2 * Real.pi))⁻¹ • ∫ v, stoppedTimeRow s χ v t * T v ∂μ
  simp_rw [hLeft]
  rw [integral_const_mul, integral_integral_swap hK, Complex.real_smul, Complex.ofReal_inv]
  change (N⁻¹ * ∫ v, (∫ k, K k v) ∂μ) / N = N⁻¹ * ∫ v, stoppedTimeRow s χ v t * T v ∂μ
  rw [mul_div_assoc, ← integral_div]
  simp_rw [hRight]

/-- Weighted early-time bound for the continuous synthesis. The bound
is uniform over crossings in the stopped interval, with the actual
transmission L¹ mass there and the tapered symbol's order-n derivative. -/
theorem stoppedPromptTime_weight_norm_le (s : IdleLaw.Setting) {χ T : Wave}
    (hT : MemLp T 2 volume) (hχ : ContDiff ℝ ∞ χ)
    (n : ℕ) {t d : ℝ} (hd : 0 ≤ d)
    (hcenter : ∀ v ∈ stoppedCrossingWindow s, t + d ≤ stoppedCenter s v) :
    d ^ n * ‖stoppedPromptTime s χ T t‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (derivativeL1 (taperedEnvelope s χ) n / Real.sqrt (2 * Real.pi) *
          ∫ v in stoppedCrossingWindow s, ‖T v‖) := by
  let μ := (volume : Measure ℝ).restrict (stoppedCrossingWindow s)
  let A := derivativeL1 (taperedEnvelope s χ) n / Real.sqrt (2 * Real.pi)
  let w := fun v => stoppedTimeRow s χ v t
  obtain ⟨hSmooth, hSupport⟩ := taperedEnvelope_smooth_compact s hχ
  have hwave := Bplus_continuous (hSmooth.continuous.integrable_of_hasCompactSupport hSupport)
  have hW : Continuous w := hwave.comp (by dsimp [stoppedCenter]; fun_prop)
  have hw : MeasurableSet (stoppedCrossingWindow s) := measurableSet_Icc
  have hV : Integrable T μ :=
    (integrable_indicator_iff hw).mp (stoppedTransmission_integrable s hT)
  have hMajor : Integrable (fun v => A * ‖T v‖) μ := hV.norm.const_mul A
  have hBound : ∀ᵐ v ∂μ, d ^ n * ‖w v * T v‖ ≤ A * ‖T v‖ := by
    filter_upwards [ae_restrict_mem hw] with v hv
    have hgap : d ≤ |t - stoppedCenter s v| := by
      have h := hcenter v hv
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hRow := Bplus_weight_norm_le hSmooth hSupport n (t - stoppedCenter s v)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hgap _) (norm_nonneg _)).trans hRow)
      (norm_nonneg _)
  rw [stoppedPromptTime_eq_integral s hT hχ, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  change d ^ n * ‖∫ v, w v * T v ∂μ‖ ≤ A * ∫ v, ‖T v‖ ∂μ
  rw [← show ‖(d ^ n : ℝ) • (∫ v, w v * T v ∂μ)‖ =
      d ^ n * ‖∫ v, w v * T v ∂μ‖ by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hd n)], ← integral_smul, ← integral_const_mul]
  apply norm_integral_le_of_norm_le hMajor
  filter_upwards [hBound] with v hv
  rwa [norm_smul, Real.norm_of_nonneg (pow_nonneg hd n)]


/-- The opening transform of the stopped physical fibre has the
continuous stopped-row synthesis with the spatial join shift retained. -/
theorem stoppedPromptFibre_tapered_eq (H : Harmonics) (s : IdleLaw.Setting)
    (l : Tag) (R : ℝ) (a : Component) (direction : Angle) {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (hm : 0 < M l) {T : Wave}
    (hT : MemLp T 2 volume) (hAge : joinAge R l = opens s) (hMass : M l = M (tag s))
    (t : ℝ) :
    Bplus (fun k => (openingFrequency s k : ℂ) *
      stoppedPromptFibre H s l R a direction hχ hχ₁ hm hT k) t =
      ((angularFiber H monopole direction.val a : ℂ) * (Real.sqrt (M (tag s)) : ℂ)) *
        stoppedPromptTime s χ T (t - ⟪centre l, direction.val⟫_ℝ) := by
  let X := ⟪centre l, direction.val⟫_ℝ
  let A := (angularFiber H monopole direction.val a : ℂ) * (Real.sqrt (M (tag s)) : ℂ)
  let g := fun k => taperedEnvelope s χ k * crossingIntegral s T k
  have he : (fun k => (openingFrequency s k : ℂ) *
      stoppedPromptFibre H s l R a direction hχ hχ₁ hm hT k) =ᵐ[volume]
        fun k => A * (cis (-X * k) * g k) := by
    filter_upwards [stoppedPromptFibre_ae H s l R a direction hχ hχ₁ hm hT hAge hMass]
      with k hk
    rw [hk]
    unfold A X g taperedEnvelope
    rw [neg_mul]
    ring
  change Bplus _ t = A * Bplus g (t - X)
  rw [← Bplus_modulated g X t]
  unfold Bplus
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with k hk
  rw [hk, mul_left_comm]


/-- Squared early intensity of the continuous stopped synthesis. The
caller supplies the crossing margin and bounds the displayed derivative
and in-window transmission norms at the desired scale. -/
theorem stoppedPromptTime_early_sq_le (s : IdleLaw.Setting) {χ T : Wave}
    (hT : MemLp T 2 volume) (hχ : ContDiff ℝ ∞ χ)
    {n : ℕ} (hn : 0 < n) {a margin : ℝ} (hm : 0 < margin)
    (hcenter : ∀ v ∈ stoppedCrossingWindow s, a + margin ≤ stoppedCenter s v) :
    let A := (Real.sqrt (2 * Real.pi))⁻¹ *
      (derivativeL1 (taperedEnvelope s χ) n / Real.sqrt (2 * Real.pi) *
        ∫ v in stoppedCrossingWindow s, ‖T v‖)
    IntegrableOn (fun t => ‖stoppedPromptTime s χ T t‖ ^ 2) (Iic a) ∧
      (∫ t in Iic a, ‖stoppedPromptTime s χ T t‖ ^ 2) ≤
        A ^ 2 * (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  let A := (Real.sqrt (2 * Real.pi))⁻¹ *
    (derivativeL1 (taperedEnvelope s χ) n / Real.sqrt (2 * Real.pi) *
      ∫ v in stoppedCrossingWindow s, ‖T v‖)
  let b := a + margin
  let w := stoppedPromptTime s χ T
  let μ := (volume : Measure ℝ).restrict (stoppedCrossingWindow s)
  have hV : Integrable T μ :=
    (integrable_indicator_iff (show MeasurableSet (stoppedCrossingWindow s) from
      measurableSet_Icc)).mp (stoppedTransmission_integrable s hT)
  obtain ⟨hSmooth, hSupport⟩ := taperedEnvelope_smooth_compact s hχ
  have hCont : Continuous (fun p : ℝ × ℝ => stoppedTimeRow s χ p.2 p.1) := by
    apply (Bplus_continuous (hSmooth.continuous.integrable_of_hasCompactSupport hSupport)).comp
    unfold stoppedCenter
    fun_prop
  have hMeas : AEStronglyMeasurable w volume := by
    have hK : AEStronglyMeasurable
        (fun p : ℝ × ℝ => stoppedTimeRow s χ p.2 p.1 * T p.2) (volume.prod μ) :=
      hCont.measurable.aestronglyMeasurable.mul hV.aestronglyMeasurable.comp_snd
    exact (hK.integral_prod_right'.const_smul (Real.sqrt (2 * Real.pi))⁻¹).congr
      (ae_of_all _ fun t => (stoppedPromptTime_eq_integral s hT hχ t).symm)
  let q := -(2 * (n : ℝ))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : q < -1 := by dsimp [q]; linarith
  let g := fun y : ℝ => ‖w (b - y)‖ ^ 2
  have hPoint (y : ℝ) (hy : y ∈ Ioi margin) : g y ≤ A ^ 2 * y ^ q := by
    have hy₀ : 0 < y := hm.trans hy
    have hp := stoppedPromptTime_weight_norm_le s hT hχ n hy₀.le
      (t := b - y) (fun v hv => by
        rw [sub_add_cancel]
        exact hcenter v hv)
    have hle : ‖w (b - y)‖ ≤ A / y ^ n :=
      (le_div_iff₀ (pow_pos hy₀ n)).mpr (by rw [mul_comm]; exact hp)
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq ?_
    rw [div_pow, ← pow_mul, div_eq_mul_inv, show q = -((n * 2 : ℕ) : ℝ) by
      unfold q
      push_cast
      ring, Real.rpow_neg hy₀.le, Real.rpow_natCast]
  have hMajor := (integrableOn_Ioi_rpow_of_lt hq hm).const_mul (A ^ 2)
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left b
  have hEmb := (Homeomorph.subLeft b).measurableEmbedding
  have hgi : IntegrableOn g (Ioi margin) := by
    apply hMajor.mono' (((hMeas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).norm.pow
      2).mono_ac Measure.restrict_le_self.absolutelyContinuous)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change ‖g y‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ g y from sq_nonneg _)]
    exact hPoint y hy
  have hTransform : (fun t : ℝ => b - t) ⁻¹' Ioi margin = Iio a := by
    ext t
    simp [b]
  have hRecover : g ∘ (fun t : ℝ => b - t) = fun t => ‖w t‖ ^ 2 := by
    funext t
    simp [g]
  have hi := (hmp.integrableOn_comp_preimage hEmb).2 hgi
  have he := hmp.setIntegral_preimage_emb hEmb g (Ioi margin)
  rw [hTransform, hRecover, IntegrableOn, restrict_Iio_eq_restrict_Iic] at hi
  change (∫ t in (fun t : ℝ => b - t) ⁻¹' Ioi margin, (g ∘ (fun t : ℝ => b - t)) t) =
    ∫ t in Ioi margin, g t at he
  rw [hTransform, hRecover, restrict_Iio_eq_restrict_Iic] at he
  refine ⟨hi, he.le.trans ((setIntegral_mono_on hgi hMajor measurableSet_Ioi hPoint).trans_eq ?_)⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hq hm]
  have hPower : q + 1 = 1 - 2 * (n : ℝ) := by unfold q; ring
  rw [hPower, neg_div, ← div_neg, show -(1 - 2 * (n : ℝ)) = 2 * (n : ℝ) - 1 by ring]


/-- The squared early-intensity bound on a physical reference fibre,
including the spatial displacement and monopole normalization. -/
theorem stoppedPromptFibre_early_sq_le (H : Harmonics) (s : IdleLaw.Setting)
    (l : Tag) (R : ℝ) (a : Component) (direction : Angle) {χ : Wave}
    (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (hm : 0 < M l) {T : Wave}
    (hT : MemLp T 2 volume) (hAge : joinAge R l = opens s) (hMass : M l = M (tag s))
    {n : ℕ} (hn : 0 < n) {aCut margin : ℝ} (hmargin : 0 < margin)
    (hcenter : ∀ v ∈ stoppedCrossingWindow s,
      aCut - ⟪centre l, direction.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    let w := stoppedPromptFibre H s l R a direction hχ.continuous.measurable hχ₁ hm hT
    let A := (Real.sqrt (2 * Real.pi))⁻¹ *
      (derivativeL1 (taperedEnvelope s χ) n / Real.sqrt (2 * Real.pi) *
        ∫ v in stoppedCrossingWindow s, ‖T v‖)
    (∫ t in Iic aCut, ‖Bplus (fun k => (openingFrequency s k : ℂ) * w k) t‖ ^ 2) ≤
      (|angularFiber H monopole direction.val a| ^ 2 * M (tag s)) *
        (A ^ 2 * (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1))) := by
  dsimp only
  let X := ⟪centre l, direction.val⟫_ℝ
  let g := fun t => ‖stoppedPromptTime s χ T t‖ ^ 2
  have hpre : (fun t : ℝ => t - X) ⁻¹' Iic (aCut - X) = Iic aCut := by
    ext t
    simp
  have he := (measurePreserving_sub_right (volume : Measure ℝ) X).setIntegral_preimage_emb
    (Homeomorph.subRight X).measurableEmbedding g (Iic (aCut - X))
  rw [hpre] at he
  simp_rw [stoppedPromptFibre_tapered_eq H s l R a direction hχ.continuous.measurable hχ₁ hm hT hAge hMass,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (M (tag s))),
    Real.sq_sqrt (hMass ▸ hm.le)]
  rw [integral_const_mul]
  change (|angularFiber H monopole direction.val a| ^ 2 * M (tag s)) *
    (∫ t in Iic aCut, g (t - X)) ≤ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (hMass ▸ hm.le))
  simpa only [g, X, mul_pow] using
    (stoppedPromptTime_early_sq_le s hT hχ hn hmargin hcenter).2

end QG.Scalar.Evaporation.ClockJoinStoppedPrompt
