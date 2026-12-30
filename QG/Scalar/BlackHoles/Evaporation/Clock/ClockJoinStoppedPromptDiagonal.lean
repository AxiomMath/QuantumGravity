import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPrompt
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedOccupation

/-! The omitted optical diagonal of the original transmitted monopole
on the physical Cartesian carrier, including simultaneous modulation. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven QG.ScalarModel.Null
open QG.Scalar.Microscopic QG.Scalar.Scattering
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn
open scoped Classical ContDiff InnerProductSpace ComplexOrder

namespace QG.Scalar.Evaporation.ClockJoinStoppedPromptDiagonal

open ClockJoinStoppedPrompt ClockJoinStoppedOccupation ClockJoinStoppedTimeTail
open ClockJoinOldFlightMargin ClockJoinOpticalBandSupport ClockJoinPhysicalModulation
open ClockJoinOpticalRejection ClockJoinCoherentCoordinates ClockJoinOneParticle ClockJoinOpticalCountSupport
open ClockJoinIndexedTimeTail (taperedEnvelope)
open TerminalRadialPacketTail (derivativeL1)
open private taperedTimeLine taperedTimeLine_ae frequencyTaper
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOldFlightMargin
open private shiftedEarlyTail_integrable integrable_line_sq
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedOccupation
open private joinedLine_operator_ae from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPrompt
open private norm_line_squared from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport
open private lineTaper_norm_le from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinHalfThreshold

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

private theorem monopole_scalar_constant (H : Harmonics) (p : Space3) :
    angularFiber H monopole p sc = H.atMode monopole 0 := by
  have h := H.homogeneous 0 monopole.component 0 p
  simpa [angularFiber, Harmonics.atMode, monopole, sc] using h.symm

private theorem monopole_angular_sq_integrable (H : Harmonics) (a : Component) :
    Integrable (fun dir : Angle => |angularFiber H monopole dir.val a| ^ 2) solid := by
  rcases a with ⟨i, j⟩ | ⟨⟩
  · simp [angularFiber, monopole]
  · change Integrable (fun dir : Angle => |angularFiber H monopole dir.val sc| ^ 2) solid
    simp_rw [monopole_scalar_constant]
    exact integrable_const _

/-- The angular square is integrated against the original solid-angle
measure. Its scalar value is fixed by the degree-zero normalization. -/
theorem monopole_angular_sq_integral (H : Harmonics) (a : Component) :
    (∫ dir : Angle, |angularFiber H monopole dir.val a| ^ 2 ∂solid) =
      if a = sc then 1 else 0 := by
  rcases a with ⟨i, j⟩ | ⟨⟩
  · simp [angularFiber, monopole, sc]
  · change (∫ dir : Angle, |angularFiber H monopole dir.val sc| ^ 2 ∂solid) = _
    have h := H.orthogonal 0 0 monopole.component monopole.component
    simpa [angularFiber, sc, monopole, Harmonics.atMode, sq_abs, pow_two] using h

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
  {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable (I : QG.Canonical.BH.Inputs B) {R : ℝ} (hR : 0 < R)
  {q : ScalarModel.BH.Front.Fine} (hl : QG.Canonical.BH.valid B.clock.s q.1)
  (hu : workingAge q.1 (joinAge R q.1))

/-- The actual Cartesian coefficient of the literal joined prompt. -/
def promptCartesian (a : Component) : CartesianCoefficients :=
  (travelling_memLp_component I hR hl hu a).toLp _

/-- The original sharp working-band multiplier on the actual prompt. -/
def workingMask : Op lineHilbert :=
  lineTaper (promptMask_measurable q.1 (promptChartBand_measurable I hR hl))
    (promptMask_bound q.1)

/-- The sharp physical spectrum, with the unitary mass dilation and
aperture output, before the unimodular join factors are applied. -/
def promptSharpSpectrum : LineL2 :=
  let T := transmittedPrompt I (R := R) hl
  workingMask I hR hl
    (lineDilation (promptMass_pos hl) (angularLineAnalysis ((transmittedPrompt_memLp I hl hu).toLp T)))

/-- The unmodulated frequency loss of a physical radial spectrum under
the literal opening taper. -/
def lineFrequencyDefect (s : IdleLaw.Setting) (g : LineL2) : ℝ :=
  ∫ k, (1 - openingFrequency s k ^ 2) * ‖g k‖ ^ 2

theorem promptCartesian_fibre_eq (a : Component) :
    ∀ᵐ dir ∂solid,
      physicalLineFibre c (promptCartesian I hR hl hu a) dir =
        (angularFiber B.H monopole dir.val a : ℂ) •
          lineDate (⟪centre q.1, dir.val⟫_ℝ + joinAge R q.1) (promptSharpSpectrum I hR hl hu) := by
  filter_upwards [travelling_physicalLineFibre_ae I hR hl hu a] with dir hdir
  let X := ⟪centre q.1, dir.val⟫_ℝ
  let b := X + joinAge R q.1
  let A := (angularFiber B.H monopole dir.val a : ℂ)
  let g := promptSharpSpectrum I hR hl hu
  change physicalLineFibre c (promptCartesian I hR hl hu a) dir = A • lineDate b g
  apply Lp.ext
  filter_upwards [hdir, Lp.coeFn_smul A (lineDate b g),
    joinedLine_operator_ae (promptMass_pos hl) (joinAge R q.1) X
      (promptMask_measurable q.1 (promptChartBand_measurable I hR hl)) (promptMask_bound q.1)
      (transmittedPrompt_memLp I hl hu)] with k h₁ h₂ h₃
  change physicalLineFibre c (promptCartesian I hR hl hu a) dir k = _ at h₁
  change lineDate b g k = _ at h₃
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul]
  exact congrArg (A * ·) h₃.symm

/-- Both join factors drop out of the literal frequency defect. The
solid-angle integral is one on the monopole scalar and zero on tensors. -/
theorem oldFrequencyDefect_promptCartesian_eq (s : IdleLaw.Setting) (a : Component) :
    oldFrequencyDefect c s (promptCartesian I hR hl hu a) =
      (if a = sc then 1 else 0) * lineFrequencyDefect s (promptSharpSpectrum I hR hl hu) := by
  let g := promptSharpSpectrum I hR hl hu
  have h : (fun dir => lineFrequencyDefect s
      (physicalLineFibre c (promptCartesian I hR hl hu a) dir)) =ᵐ[solid]
      fun dir => |angularFiber B.H monopole dir.val a| ^ 2 * lineFrequencyDefect s g := by
    filter_upwards [promptCartesian_fibre_eq I hR hl hu a] with dir hdir
    let b := ⟪centre q.1, dir.val⟫_ℝ + joinAge R q.1
    let A := (angularFiber B.H monopole dir.val a : ℂ)
    change lineFrequencyDefect s _ = _
    rw [hdir, lineFrequencyDefect, lineFrequencyDefect, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul A (lineDate b g), lineDate_ae b g] with k h₁ h₂
    change (A • lineDate b g) k = _ at h₁
    rw [h₁, Pi.smul_apply, smul_eq_mul, h₂, norm_mul, norm_mul, Complex.norm_real,
      show ‖cis (-b * k)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul, mul_pow]
    rw [Real.norm_eq_abs]
    ring
  unfold oldFrequencyDefect
  rw [show (∫ dir, (∫ k, (1 - openingFrequency s k ^ 2) *
      ‖physicalLineFibre c (promptCartesian I hR hl hu a) dir k‖ ^ 2) ∂solid) =
      ∫ dir, lineFrequencyDefect s
        (physicalLineFibre c (promptCartesian I hR hl hu a) dir) ∂solid from rfl,
    integral_congr_ae h, integral_mul_const, monopole_angular_sq_integral]

/-- The literal sharp mask lies in the opening plateau when the prompt
and the opening have the same dyad. -/
theorem promptSharpFrequencyDefect_zero (s : IdleLaw.Setting) (hDyad : q.1.1 = s.1) :
    lineFrequencyDefect s (promptSharpSpectrum I hR hl hu) = 0 := by
  let T := transmittedPrompt I (R := R) hl
  let z := lineDilation (promptMass_pos hl) (angularLineAnalysis ((transmittedPrompt_memLp I hl hu).toLp T))
  unfold lineFrequencyDefect
  rw [← integral_zero (α := ℝ) (μ := (volume : Measure ℝ)) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [lineTaper_ae (promptMask_measurable q.1 (promptChartBand_measurable I hR hl))
      (promptMask_bound q.1) z] with k hk
  change (workingMask I hR hl z) k = _ at hk
  change (1 - openingFrequency s k ^ 2) * ‖workingMask I hR hl z k‖ ^ 2 = 0
  rw [hk]
  by_cases h : 0 < k ∧ QG.Canonical.Aperture.chartBand q.1 (M q.1 * k)
  · have hb := h.2
    unfold QG.Canonical.Aperture.chartBand at hb
    rw [mul_div_cancel_left₀ _ (promptMass_pos hl).ne', hDyad] at hb
    rw [openingFrequency_working s hb]
    ring
  · simp [promptMask, h]


private theorem taperedTimeLine_sub_norm_le (s : IdleLaw.Setting) (u v : LineL2) :
    ‖taperedTimeLine s u - taperedTimeLine s v‖ ≤ ‖u - v‖ := by
  rw [← map_sub]
  change ‖angularLineAnalysis (frequencyTaper s (u - v))‖ ≤ _
  rw [angularLineAnalysis.norm_map]
  exact ((frequencyTaper s).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (lineTaper_norm_le _ _))

private def lineEarlyTail (s : IdleLaw.Setting) (u : LineL2) (a : ℝ) : ℝ :=
  ∫ t in Iic a, ‖Bplus (fun k => (openingFrequency s k : ℂ) * u k) t‖ ^ 2

private theorem lineEarlyTail_le_comparison (s : IdleLaw.Setting) (u v : LineL2) (a : ℝ) :
    lineEarlyTail s u a ≤ 2 * ‖u - v‖ ^ 2 + 2 * lineEarlyTail s v a := by
  let U := taperedTimeLine s u
  let V := taperedTimeLine s v
  have hAE (z : LineL2) : lineEarlyTail s z a =
      ∫ t in Iic a, ‖taperedTimeLine s z t‖ ^ 2 := by
    exact integral_congr_ae ((ae_restrict_of_ae (taperedTimeLine_ae s z)).mono fun _ ht =>
      congrArg (fun r : ℂ => ‖r‖ ^ 2) ht.symm)
  have hSub : (fun t => ‖(U - V : LineL2) t‖ ^ 2) =ᵐ[volume]
      fun t => ‖U t - V t‖ ^ 2 :=
    (Lp.coeFn_sub U V).mono fun _ ht => congrArg (fun r : ℂ => ‖r‖ ^ 2) ht
  have hD : (∫ t in Iic a, ‖U t - V t‖ ^ 2) ≤ ‖U - V‖ ^ 2 := by
    rw [← integral_congr_ae (ae_restrict_of_ae hSub), norm_line_squared]
    exact setIntegral_le_integral (integrable_line_sq _) (ae_of_all _ fun _ => sq_nonneg _)
  have hC := (stoppedEarly_sq_le_of_comparison U V a
    (integrable_line_sq U).integrableOn.aestronglyMeasurable
    ((integrable_line_sq (U - V)).integrableOn.congr_fun_ae (ae_restrict_of_ae hSub))
    (integrable_line_sq V).integrableOn).2
  rw [hAE u, hAE v]
  exact hC.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hD.trans (pow_le_pow_left₀ (norm_nonneg _) (taperedTimeLine_sub_norm_le s u v) 2))
    (by norm_num)) le_rfl)

/-- The original aperture output outside the stopped window, in time
Lebesgue L² with the input prompt weight retained. -/
def exteriorTransmission (s : IdleLaw.Setting) : ℝ :=
  let T := transmittedPrompt I (R := R) hl
  let hT := transmittedPrompt_memLp I hl hu
  ‖hT.toLp T - (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)‖

/-- The difference between the sharp chart mask and the smooth symbol
on the very same stopped transmission in physical frequency units. -/
def stoppedMaskDiscrepancy (s : IdleLaw.Setting) {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) : ℝ :=
  let g := stoppedSpectrum s (promptMass_pos hl) (transmittedPrompt_memLp I hl hu)
  ‖workingMask I hR hl g - lineTaper hχ hχ₁ g‖

/-- The squared tail coefficient of the physical continuous synthesis
before inserting the angular monopole coefficient. -/
def stoppedSymbolBudget (s : IdleLaw.Setting) (χ T : Wave) (n : ℕ) (margin : ℝ) : ℝ :=
  M (tag s) *
    (((Real.sqrt (2 * Real.pi))⁻¹ *
      (derivativeL1 (taperedEnvelope s χ) n / Real.sqrt (2 * Real.pi) *
        ∫ v in stoppedCrossingWindow s, ‖T v‖)) ^ 2 *
      (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)))

/-- One squared budget for the reference error and the stopped early-time
tail. The two errors from transmission truncation and cutoff replacement
are visible separately. -/
def promptTimeBudget (s : IdleLaw.Setting) {χ : Wave} (hχ : Measurable χ)
    (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ) : ℝ :=
  4 * exteriorTransmission I hl hu s ^ 2 +
    4 * stoppedMaskDiscrepancy I hR hl hu s hχ hχ₁ ^ 2 +
    2 * stoppedSymbolBudget s χ (transmittedPrompt I (R := R) hl) n margin

/-- The simultaneous modulation changes the threshold direction by
direction. Only the angular *norm* is eliminated by monopole normalization. -/
theorem shiftedEarlyTail_promptCartesian_le (s : IdleLaw.Setting) (a : Component)
    (b d : ℝ) (X : Space3) {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    (hAge : joinAge R q.1 = opens s) (hMass : M q.1 = M (tag s))
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    (∫ dir, shiftedEarlyTail c s b d X (promptCartesian I hR hl hu a) dir ∂solid) ≤
      (if a = sc then 1 else 0) *
        promptTimeBudget I hR hl hu s hχ.continuous.measurable hχ₁ n margin := by
  let u := promptCartesian I hR hl hu a
  let T := transmittedPrompt I (R := R) hl
  let hT := transmittedPrompt_memLp I hl hu
  let χm := hχ.continuous.measurable
  let V (dir : Angle) := stoppedPromptFibre B.H s q.1 R a dir χm hχ₁ (promptMass_pos hl) hT
  let W (dir : Angle) := |angularFiber B.H monopole dir.val a| ^ 2
  let E := exteriorTransmission I hl hu s
  let D := stoppedMaskDiscrepancy I hR hl hu s χm hχ₁
  let S := stoppedSymbolBudget s χ T n margin
  let P := promptTimeBudget I hR hl hu s χm hχ₁ n margin
  have hInt : Integrable (fun dir => W dir * P) solid := (monopole_angular_sq_integrable B.H a).mul_const P
  have hBound : ∀ᵐ dir ∂solid, shiftedEarlyTail c s b d X u dir ≤ W dir * P := by
    filter_upwards [travelling_stoppedPromptFibre_norm_le I hR hl hu s a χm hχ₁] with dir hdir
    let t := stoppedThreshold c s b d X dir
    let z := physicalLineFibre c u dir
    have hDiff : ‖z - V dir‖ ^ 2 ≤ W dir * (E + D) ^ 2 := by
      change ‖z - V dir‖ ^ 2 ≤ |angularFiber B.H monopole dir.val a| ^ 2 * (E + D) ^ 2
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact hdir
    have hRef : lineEarlyTail s (V dir) t ≤ W dir * S := by
      unfold lineEarlyTail
      simpa only [V, W, S, stoppedSymbolBudget, mul_assoc] using
        stoppedPromptFibre_early_sq_le B.H s q.1 R a dir hχ hχ₁ (promptMass_pos hl) hT
          hAge hMass hn hm (hGap dir)
    change lineEarlyTail s z t ≤ _
    refine (lineEarlyTail_le_comparison s z (V dir) t).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hDiff (by norm_num))
      (mul_le_mul_of_nonneg_left hRef (by norm_num))).trans ?_
    have hSq : (E + D) ^ 2 ≤ 2 * E ^ 2 + 2 * D ^ 2 := by
      nlinarith only [sq_nonneg (E - D)]
    have hW : 0 ≤ W dir := sq_nonneg _
    change 2 * (W dir * (E + D) ^ 2) + 2 * (W dir * S) ≤
      W dir * (4 * E ^ 2 + 4 * D ^ 2 + 2 * S)
    have hAux := mul_le_mul_of_nonneg_left hSq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hW)
    nlinarith only [hAux]
  refine (integral_mono_ae (shiftedEarlyTail_integrable c s b d X u) hInt hBound).trans_eq ?_
  rw [integral_mul_const, monopole_angular_sq_integral]

/-- The exact modulated Cartesian effect of the literal prompt. Its
sharp working-band loss remains separate from the two stopped errors. -/
theorem promptCartesian_diag_le (s : IdleLaw.Setting) (a : Component)
    (b d : ℝ) (X : Space3) {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    (hAge : joinAge R q.1 = opens s) (hMass : M q.1 = M (tag s))
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    let v := cartesianModulation d X (promptCartesian I hR hl hu a)
    (⟪v, (1 - cartesianOpening c s b) v⟫_ℂ).re ≤
      (if a = sc then 1 else 0) *
        (lineFrequencyDefect s (promptSharpSpectrum I hR hl hu) +
          promptTimeBudget I hR hl hu s hχ.continuous.measurable hχ₁ n margin) := by
  dsimp only
  rw [cartesian_old_diag_eq, oldFrequencyDefect_promptCartesian_eq, mul_add]
  exact add_le_add le_rfl
    (shiftedEarlyTail_promptCartesian_le I hR hl hu s a b d X hχ hχ₁ hAge hMass hn hm hGap)


open private cartesian_norm_sq_fubini from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity
open private length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private openingOptical_apply from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalRejection

private theorem physicalLineFibre_sub_ae (c : Constants) (u v : CartesianCoefficients) :
    ∀ᵐ dir ∂solid, physicalLineFibre c (u - v) dir =
      physicalLineFibre c u dir - physicalLineFibre c v dir := by
  let U := radialFubini solid (radialChart u)
  let V := radialFubini solid (radialChart v)
  filter_upwards [Lp.coeFn_sub U V] with dir hd
  change (lineDilation (length_pos c)).symm (radialFubini solid (radialChart (u - v)) dir) = _
  rw [map_sub, map_sub]
  change (lineDilation (length_pos c)).symm ((U - V : TimeFibres) dir) = _
  rw [hd, Pi.sub_apply, map_sub]

private theorem physicalLineFibre_smul_ae (c : Constants) (a : ℂ) (u : CartesianCoefficients) :
    ∀ᵐ dir ∂solid, physicalLineFibre c (a • u) dir = a • physicalLineFibre c u dir := by
  let U := radialFubini solid (radialChart u)
  filter_upwards [Lp.coeFn_smul a U] with dir hd
  change (lineDilation (length_pos c)).symm (radialFubini solid (radialChart (a • u)) dir) = _
  rw [map_smul, map_smul]
  change (lineDilation (length_pos c)).symm ((a • U : TimeFibres) dir) = _
  rw [hd, Pi.smul_apply, map_smul]

private theorem lineEarlyTail_smul (s : IdleLaw.Setting) (a : ℂ) (u : LineL2) (b : ℝ) :
    lineEarlyTail s (a • u) b = ‖a‖ ^ 2 * lineEarlyTail s u b := by
  have h (t : ℝ) : Bplus (fun k => (openingFrequency s k : ℂ) * (a • u : LineL2) k) t =
      a * Bplus (fun k => (openingFrequency s k : ℂ) * u k) t := by
    unfold Bplus
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a u] with k hk
    rw [hk, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [lineEarlyTail, h, norm_mul, mul_pow]
  rw [integral_const_mul]

private theorem shiftedEarlyTail_smul_ae (c : Constants) (s : IdleLaw.Setting)
    (b d : ℝ) (X : Space3) (u : CartesianCoefficients) (a : ℂ) :
    (shiftedEarlyTail c s b d X (a • u)) =ᵐ[solid]
      fun dir => ‖a‖ ^ 2 * shiftedEarlyTail c s b d X u dir := by
  filter_upwards [physicalLineFibre_smul_ae c a u] with dir hd
  change lineEarlyTail s (physicalLineFibre c (a • u) dir) _ =
    ‖a‖ ^ 2 * lineEarlyTail s (physicalLineFibre c u dir) _
  rw [hd, lineEarlyTail_smul]

/-- Comparing two Cartesian coefficients before the simultaneous phase
costs their norm in the original Cartesian L² space. -/
theorem shiftedEarlyTail_le_cartesianComparison (c : Constants) (s : IdleLaw.Setting)
    (b d : ℝ) (X : Space3) (u v : CartesianCoefficients) :
    (∫ dir, shiftedEarlyTail c s b d X u dir ∂solid) ≤
      2 * ‖u - v‖ ^ 2 + 2 * ∫ dir, shiftedEarlyTail c s b d X v dir ∂solid := by
  let g := radialFubini solid (radialChart (u - v))
  have hg : (fun dir => ‖physicalLineFibre c u dir - physicalLineFibre c v dir‖ ^ 2) =ᵐ[solid]
      fun dir => ‖g dir‖ ^ 2 := by
    filter_upwards [physicalLineFibre_sub_ae c u v] with dir h
    rw [← h]
    exact congrArg (· ^ (2 : ℕ)) ((lineDilation (length_pos c)).symm.norm_map (g dir))
  have hi := (cartesian_norm_sq_fubini (u - v)).1.congr hg.symm
  have hV := shiftedEarlyTail_integrable c s b d X v
  refine (integral_mono_ae (shiftedEarlyTail_integrable c s b d X u)
    ((hi.const_mul 2).add (hV.const_mul 2)) ?_).trans_eq ?_
  · exact ae_of_all _ fun dir => lineEarlyTail_le_comparison s (physicalLineFibre c u dir)
      (physicalLineFibre c v dir) (stoppedThreshold c s b d X dir)
  · change (∫ dir, 2 * ‖physicalLineFibre c u dir - physicalLineFibre c v dir‖ ^ 2 +
        2 * shiftedEarlyTail c s b d X v dir ∂solid) = _
    rw [integral_add (hi.const_mul _) (hV.const_mul _), integral_const_mul, integral_const_mul,
      integral_congr_ae hg, ← (cartesian_norm_sq_fubini (u - v)).2]

/-- The attained old-row comparison is measured componentwise on the
original Cartesian carrier. Only the reference itself is monopolar. -/
def reachedPromptBudget (s : IdleLaw.Setting) (u : PhysicalModes.E) (weight : ℂ)
    {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ) : ℝ :=
  let uC : Component → CartesianCoefficients := fun a => u a
  (∑ a, oldFrequencyDefect c s (uC a)) +
    2 * (∑ a, ‖uC a - weight • promptCartesian I hR hl hu a‖ ^ 2) +
    2 * ‖weight‖ ^ 2 * promptTimeBudget I hR hl hu s hχ hχ₁ n margin

/-- The exact old physical diagonal is bounded by the reached Cartesian
comparison and the literal prompt allowance. The other old components
retain their comparison errors and their original frequency losses. -/
theorem oldOptical_diag_le_reachedPromptBudget (s : IdleLaw.Setting)
    (b d : ℝ) (X : Space3) (u : PhysicalModes.E) (weight : ℂ)
    {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    (hAge : joinAge R q.1 = opens s) (hMass : M q.1 = M (tag s))
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    let v := physicalModulation d X u
    (⟪v, (1 - openingOptical c s b) v⟫_ℂ).re ≤
      reachedPromptBudget I hR hl hu s u weight hχ.continuous.measurable hχ₁ n margin := by
  dsimp only
  let v := physicalModulation d X u
  let P := promptTimeBudget I hR hl hu s hχ.continuous.measurable hχ₁ n margin
  have hSum : (∑ a : Component, (if a = sc then 1 else 0) * (2 * ‖weight‖ ^ 2 * P)) =
      2 * ‖weight‖ ^ 2 * P := by
    rw [Finset.sum_eq_single sc]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  rw [PiLp.inner_apply, Complex.re_sum, reachedPromptBudget, Finset.mul_sum, ← hSum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  change (⟪v a, v a - openingOptical c s b v a⟫_ℂ).re ≤ _
  rw [openingOptical_apply]
  let z : CartesianCoefficients := u a
  change (⟪cartesianModulation d X z, (1 - cartesianOpening c s b)
    (cartesianModulation d X z)⟫_ℂ).re ≤
    (oldFrequencyDefect c s z + 2 * ‖z - weight • promptCartesian I hR hl hu a‖ ^ 2) +
      (if a = sc then 1 else 0) * (2 * ‖weight‖ ^ 2 * P)
  rw [cartesian_old_diag_eq, add_assoc]
  apply add_le_add le_rfl
  refine (shiftedEarlyTail_le_cartesianComparison c s b d X z
    (weight • promptCartesian I hR hl hu a)).trans (add_le_add le_rfl ?_)
  rw [integral_congr_ae (shiftedEarlyTail_smul_ae c s b d X _ weight), integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (shiftedEarlyTail_promptCartesian_le I hR hl hu s a b d X hχ hχ₁ hAge hMass hn hm hGap)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖weight‖))
  change 2 * (‖weight‖ ^ 2 * (∫ dir, shiftedEarlyTail c s b d X
    (promptCartesian I hR hl hu a) dir ∂solid)) ≤ (if a = sc then 1 else 0) * (2 * ‖weight‖ ^ 2 * P)
  convert h using 1 <;> ring

variable (x) (H : Harmonics) (s : IdleLaw.Setting)

local notation "K" => openingWaveCombine x H s

/-- The native count budget retains every spectator contraction. -/
def reachedPromptCountBudget (d : ℝ) (X : Space3) (v : (K).total.E) (count : ℕ)
    (weight : FibreIndex physicalModel count → ℂ)
    {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ) : ℝ :=
  ∑' i, reachedPromptBudget I hR hl hu s
    (frozenOldFibre x H s d X v count i) (weight i) hχ hχ₁ n margin

/-- The original old count generator sums the physical prompt prices
and the reached comparisons before any spectator is discarded. -/
theorem oldMarginGenerator_diag_le_reachedPromptCountBudget (b d : ℝ) (X : Space3)
    (v : (K).total.E) (count : ℕ) (weight : FibreIndex physicalModel count → ℂ)
    {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    (hAge : joinAge R q.1 = opens s) (hMass : M q.1 = M (tag s))
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v)
    (hSum : Summable fun i => reachedPromptBudget I hR hl hu s
      (frozenOldFibre x H s d X v count i) (weight i) hχ.continuous.measurable hχ₁ n margin) :
    let w := physicalInputCoordinates x H s v count
    (⟪w, oldMarginGenerator c s b count w⟫_ℂ).re ≤
      reachedPromptCountBudget (x := x) I hR hl hu H s d X v count weight hχ.continuous.measurable hχ₁
        n margin := by
  dsimp only
  have hDiag := hasSum_oldMarginGenerator_diag c s b count (physicalInputCoordinates x H s v count)
  rw [← hDiag.tsum_eq]
  apply hDiag.summable.tsum_le_tsum _ hSum
  intro i
  have h := oldOptical_diag_le_reachedPromptBudget I hR hl hu s b d X
    (frozenOldFibre x H s d X v count i) (weight i) hχ hχ₁ hAge hMass hn hm hGap
  simpa only [frozenOldFibre, LinearIsometryEquiv.apply_symm_apply] using h


/-- The literal travelling monopole has zero tensor coefficients on
the Cartesian carrier. This identity applies only to the reference. -/
theorem promptCartesian_tensor_eq_zero (i j : Axis) :
    promptCartesian I hR hl hu (tt i j) = 0 := by
  apply Lp.ext
  filter_upwards [(travelling_memLp_component I hR hl hu (tt i j)).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with k hk hz
  change promptCartesian I hR hl hu (tt i j) k = _ at hk
  rw [hk, hz, travelling_eq_transmittedPrompt_radial I hR hl hu, atJoin_phase]
  simp [radialMode, QG.ScalarModel.dilate, BH.mode, angularFiber, monopole, tt]

/-- The already installed spatial join shifts the same angular
threshold as the simultaneous external spatial modulation. -/
theorem stoppedThreshold_sub_join_centre (c : Constants) (s : IdleLaw.Setting)
    (b d : ℝ) (X centreAtJoin : Space3) (dir : Angle) :
    stoppedThreshold c s b d X dir - ⟪centreAtJoin, dir.val⟫_ℝ =
      stoppedThreshold c s b d (X + c.length • centreAtJoin) dir := by
  unfold stoppedThreshold ClockJoinOpticalModulation.opticalShift
  rw [inner_add_left, real_inner_smul_left, ← add_assoc d,
    add_div (d + ⟪X, dir.val⟫_ℝ), mul_div_cancel_left₀ _ (length_pos c).ne']
  ring

/-- At the actual clock scaling, the common free date cancels exactly.
The remaining bound is on the sum of the two spatial displacements. -/
theorem stoppedPrompt_gap_free_date_eventually (c : Constants) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      κ * r j ≤ M (tag s) →
      ∀ (b m d : ℝ) (X centreAtJoin : Space3), |m| ≤ r j → |d| ≤ r j →
        ‖X + c.length • centreAtJoin‖ ≤ r j →
        ∀ dir v, v ∈ stoppedCrossingWindow s →
          stoppedThreshold c s (b + m) (c.length * b + d) X dir -
            ⟪centreAtJoin, dir.val⟫_ℝ + (κ / 4) * r j ^ (5 / 2 : ℝ) ≤ stoppedCenter s v := by
  filter_upwards [stoppedReference_gap_free_date_eventually c hκ] with j hj s hs hM
    b m d X Y hm hd hX dir v hv
  rw [stoppedThreshold_sub_join_centre]
  exact hj s hs hM b m d (X + c.length • Y) hm hd hX dir v hv

end QG.Scalar.Evaporation.ClockJoinStoppedPromptDiagonal
