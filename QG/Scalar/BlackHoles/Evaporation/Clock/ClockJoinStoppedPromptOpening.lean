import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptTransmission

/-! The stopped Cartesian comparison at the literal opening of the
installed flight, with solid-angle phases and every reached spectator. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven QG.ScalarModel.Null
open QG.Scalar.Microscopic QG.Scalar.Scattering
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn
open scoped Classical ContDiff InnerProductSpace ComplexOrder

namespace QG.Scalar.Evaporation.ClockJoinStoppedPromptOpening

open ClockJoinStoppedPrompt ClockJoinStoppedPromptDiagonal ClockJoinStoppedPromptTransmission
open ClockJoinStoppedOccupation ClockJoinStoppedTimeTail ClockJoinOldFlightMargin
open ClockJoinOpticalBandSupport ClockJoinPhysicalModulation ClockJoinOpticalRejection
open ClockJoinCoherentCoordinates ClockJoinOneParticle ClockJoinOpticalCountSupport

open private atJoin_radial_memLp joinedRadial_fibre joinedLine_operator_ae lineDate_norm_le lineTaper_norm_le
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPrompt
open private monopole_angular_sq_integrable lineEarlyTail lineEarlyTail_le_comparison shiftedEarlyTail_smul_ae
  from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptDiagonal
open private stoppedDifference_sq_eq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptTransmission
open private shiftedEarlyTail_integrable from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedOccupation
open private openingOptical_apply from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalRejection
open private norm_line_squared from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
  {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System field f J F}
variable (I : QG.Canonical.BH.Inputs B) {R : ℝ} (hR : 0 < R)
  {q : ScalarModel.BH.Front.Fine} (hl : QG.Canonical.BH.valid B.clock.s q.1)
  (s : IdleLaw.Setting) (hAge : joinAge R q.1 = opens s) (hKey : key q.1 = s)

local notation "T" => transmittedPrompt I (R := R) hl
local notation "hT" =>
  transmittedPrompt_memLp_of_horizontal I hl hR (matched_opening_mem_horizontal s hAge hKey)

private theorem openingMass_eq (l : Tag) (s : IdleLaw.Setting) (hk : key l = s) :
    M l = M (tag s) := by
  rw [← hk]
  rfl

include s hAge hKey in
theorem travelling_memLp (a : Component) :
    MemLp (fun k => QG.Canonical.OldPrompt.travelling I R hR q hl k a) 2 volume := by
  rw [travelling_eq_transmittedPrompt_of_horizontal I hl hR (matched_opening_mem_horizontal s hAge hKey)]
  apply atJoin_radial_memLp c R q.1 B.H (promptMass_pos hl) a
  exact (QG.Canonical.OpticalFourier.analysis_memLp hT).indicator
    (promptChartBand_measurable I hR hl).nullMeasurableSet

/-- The literal old Cartesian prompt with both installed join phases. -/
def openingPromptCartesian (a : Component) : CartesianCoefficients :=
  (travelling_memLp I hR hl s hAge hKey a).toLp _

/-- The same opening prompt in the physical radial spectrum before the
unitary temporal and angularly dependent spatial join phases. -/
def openingPromptSpectrum : LineL2 :=
  workingMask I hR hl (lineDilation (promptMass_pos hl) (angularLineAnalysis ((hT).toLp T)))

theorem openingPromptCartesian_fibre_eq (a : Component) :
    ∀ᵐ dir ∂solid,
      physicalLineFibre c (openingPromptCartesian I hR hl s hAge hKey a) dir =
        (angularFiber B.H monopole dir.val a : ℂ) •
          lineDate (⟪centre q.1, dir.val⟫_ℝ + joinAge R q.1)
            (openingPromptSpectrum I hR hl s hAge hKey) := by
  let g := frequencyCut {k | QG.Canonical.Aperture.chartBand q.1 k}
    (QG.Canonical.OpticalFourier.analysis T)
  have hg : MemLp g 2 volume :=
    (QG.Canonical.OpticalFourier.analysis_memLp hT).indicator
      (promptChartBand_measurable I hR hl).nullMeasurableSet
  have he : openingPromptCartesian I hR hl s hAge hKey a =
      (atJoin_radial_memLp c R q.1 B.H (promptMass_pos hl) a hg).toLp _ := by
    apply Lp.ext
    exact (travelling_memLp I hR hl s hAge hKey a).coeFn_toLp.trans
      ((EventuallyEq.of_eq (congrArg (fun A : Amp => fun k => A k a)
        (travelling_eq_transmittedPrompt_of_horizontal I hl hR (matched_opening_mem_horizontal s hAge hKey)))).trans
      (atJoin_radial_memLp c R q.1 B.H (promptMass_pos hl) a hg).coeFn_toLp.symm)
  rw [he]
  filter_upwards [joinedRadial_fibre c R q.1 B.H (promptMass_pos hl) a hg] with dir hdir
  let X := ⟪centre q.1, dir.val⟫_ℝ
  let A := (angularFiber B.H monopole dir.val a : ℂ)
  let z := openingPromptSpectrum I hR hl s hAge hKey
  apply Lp.ext
  filter_upwards [hdir, Lp.coeFn_smul A (lineDate (X + joinAge R q.1) z),
    joinedLine_operator_ae (promptMass_pos hl) (joinAge R q.1) X
      (promptMask_measurable q.1 (promptChartBand_measurable I hR hl)) (promptMask_bound q.1)
      hT] with k h₁ h₂ h₃
  change (lineDate (X + joinAge R q.1) z) k = _ at h₃
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]
  by_cases hp : 0 < k <;> by_cases hb : QG.Canonical.Aperture.chartBand q.1 (M q.1 * k) <;>
    simp [joinedLine, promptMask, g, X, A, frequencyCut, hp, hb]

/-- The reached reference is on the plateau of the opening frequency
taper in the same dyad. Modulation affects the early-time term only. -/
theorem openingPrompt_frequencyDefect_zero (a : Component) :
    oldFrequencyDefect c s (openingPromptCartesian I hR hl s hAge hKey a) = 0 := by
  have hDyad : q.1.1 = s.1 := congrArg Prod.fst hKey
  let u := openingPromptCartesian I hR hl s hAge hKey a
  let z := lineDilation (promptMass_pos hl) (angularLineAnalysis ((hT).toLp T))
  let C := workingMask I hR hl
  let taper := promptMask_measurable q.1 (promptChartBand_measurable I hR hl)
  unfold oldFrequencyDefect
  rw [← integral_zero (α := Angle) (μ := solid) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [openingPromptCartesian_fibre_eq I hR hl s hAge hKey a] with dir hdir
  let b := ⟪centre q.1, dir.val⟫_ℝ + joinAge R q.1
  let A := (angularFiber B.H monopole dir.val a : ℂ)
  change (∫ k, (1 - openingFrequency s k ^ 2) * ‖physicalLineFibre c u dir k‖ ^ 2) = 0
  change physicalLineFibre c u dir = A • lineDate b (C z) at hdir
  rw [hdir, ← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul A (lineDate b (C z)), lineDate_ae b (C z),
    lineTaper_ae taper (promptMask_bound q.1) z] with k h₁ h₂ h₃
  change (C z) k = _ at h₃
  rw [h₁, Pi.smul_apply, h₂, h₃]
  by_cases hk : 0 < k ∧ QG.Canonical.Aperture.chartBand q.1 (M q.1 * k)
  · have hb := hk.2
    unfold QG.Canonical.Aperture.chartBand at hb
    rw [mul_div_cancel_left₀ _ (promptMass_pos hl).ne', hDyad] at hb
    simp [openingFrequency_working s hb]
  · simp [promptMask, hk]

/-- The actual output outside the crossed window, in the full Lebesgue line. -/
def openingExteriorNorm : ℝ :=
  ‖(hT).toLp T - (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)‖

/-- The sharp-to-smooth discrepancy on the same stopped output. -/
def openingMaskDiscrepancy {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) : ℝ :=
  let G := stoppedSpectrum s (promptMass_pos hl) hT
  ‖workingMask I hR hl G - lineTaper hχ hχ₁ G‖

/-- The only mask error is measured against the literal stopped spectrum
in the original physical frequency variable. -/
theorem openingMaskDiscrepancy_sq_eq {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) :
    openingMaskDiscrepancy I hR hl s hAge hKey hχ hχ₁ ^ 2 =
      ∫ k, ‖promptMask q.1 k - χ k‖ ^ 2 *
        ‖stoppedSpectrum s (promptMass_pos hl) hT k‖ ^ 2 := by
  let G := stoppedSpectrum s (promptMass_pos hl) hT
  let C := workingMask I hR hl
  let D := lineTaper hχ hχ₁
  change ‖C G - D G‖^2 = _
  rw [norm_line_squared]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (C G) (D G),
    lineTaper_ae (promptMask_measurable q.1 (promptChartBand_measurable I hR hl))
      (promptMask_bound q.1) G, lineTaper_ae hχ hχ₁ G] with k hk hc hd
  change (C G - D G) k = C G k - D G k at hk
  change (C G) k = _ at hc
  change (D G) k = _ at hd
  rw [hk, hc, hd, ← sub_mul, norm_mul, mul_pow]

/-- The three squared prices on the actual opening prompt. -/
def openingPromptTimeBudget {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    (n : ℕ) (margin : ℝ) : ℝ :=
  4 * openingExteriorNorm I hR hl s hAge hKey ^ 2 +
    4 * openingMaskDiscrepancy I hR hl s hAge hKey hχ hχ₁ ^ 2 +
    2 * stoppedSymbolBudget s χ T n margin

/-- Put the transmitted-prompt moment, with its literal gain, into
the squared opening diagonal allowance. -/
theorem openingPromptTimeBudget_le_moment {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ)
    (hFit : ∀ v, let φ := (I.released.optical q.1 hl).coordinate (joinAge R q.1 / M q.1)
      0 < deriv φ v ∧ |φ v - v| ≤ r q.1.1 / 2)
    (hMoment : Integrable (fun v => |v|^n * ‖incidentSample I (q := q) v‖^2)) :
    openingPromptTimeBudget I hR hl s hAge hKey hχ hχ₁ n margin ≤
      4 * (promptWeight q.1 * ((∫ v, |v|^n * ‖incidentSample I (q := q) v‖^2) /
        (r s.1 / 2)^n)) +
      4 * openingMaskDiscrepancy I hR hl s hAge hKey hχ hχ₁ ^ 2 +
      2 * stoppedSymbolBudget s χ T n margin := by
  have hDyad : q.1.1 = s.1 := congrArg Prod.fst hKey
  unfold openingPromptTimeBudget openingExteriorNorm
  rw [stoppedDifference_sq_eq]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left
      (transmittedPrompt_tail_le_dyadic_moment I hl s hDyad hFit n hMoment)
      (by norm_num : (0 : ℝ) ≤ 4)) le_rfl) le_rfl

private theorem openingFibre_stopped_norm_le (a : Component) {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) :
    ∀ᵐ dir ∂solid,
      ‖physicalLineFibre c (openingPromptCartesian I hR hl s hAge hKey a) dir -
        stoppedPromptFibre B.H s q.1 R a dir hχ hχ₁ (promptMass_pos hl) hT‖ ≤
      |angularFiber B.H monopole dir.val a| *
        (openingExteriorNorm I hR hl s hAge hKey +
          openingMaskDiscrepancy I hR hl s hAge hKey hχ hχ₁) := by
  let U := angularLineAnalysis.trans (lineDilation (promptMass_pos hl))
  let z := (hT).toLp T
  let v := (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)
  let G := U v
  let C := workingMask I hR hl
  let D := lineTaper hχ hχ₁
  filter_upwards [openingPromptCartesian_fibre_eq I hR hl s hAge hKey a] with dir hdir
  let P := lineDate (⟪centre q.1, dir.val⟫_ℝ + joinAge R q.1)
  let A := (angularFiber B.H monopole dir.val a : ℂ)
  rw [hdir]
  change ‖A • P (C (U z)) - A • P (D G)‖ ≤ |angularFiber B.H monopole dir.val a| *
    (‖z - v‖ + ‖C G - D G‖)
  rw [← smul_sub, ← map_sub, norm_smul]
  change ‖A‖ * ‖P (C (U z) - D G)‖ ≤ |angularFiber B.H monopole dir.val a| *
    (‖z - v‖ + ‖C G - D G‖)
  rw [Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (lineDate_norm_le _ _).trans ?_
  rw [show C (U z) - D G = C (U z - G) + (C G - D G) by rw [map_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (lineTaper_norm_le _ _ (U z - G)).trans_eq ?_
  change ‖U z - U v‖ = ‖z - v‖
  rw [← map_sub, U.norm_map]

theorem openingPrompt_earlyTail_le (a : Component)
    (b d : ℝ) (X : Space3) {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    (∫ dir, shiftedEarlyTail c s b d X (openingPromptCartesian I hR hl s hAge hKey a) dir ∂solid) ≤
      (if a = sc then 1 else 0) *
        openingPromptTimeBudget I hR hl s hAge hKey hχ.continuous.measurable hχ₁ n margin := by
  let u := openingPromptCartesian I hR hl s hAge hKey a
  let χm := hχ.continuous.measurable
  let V (dir : Angle) := stoppedPromptFibre B.H s q.1 R a dir χm hχ₁ (promptMass_pos hl) hT
  let W (dir : Angle) := |angularFiber B.H monopole dir.val a| ^ 2
  let E := openingExteriorNorm I hR hl s hAge hKey
  let D := openingMaskDiscrepancy I hR hl s hAge hKey χm hχ₁
  let S := stoppedSymbolBudget s χ T n margin
  let P := openingPromptTimeBudget I hR hl s hAge hKey χm hχ₁ n margin
  have hInt : Integrable (fun dir => W dir * P) solid := (monopole_angular_sq_integrable B.H a).mul_const P
  have hBound : ∀ᵐ dir ∂solid, shiftedEarlyTail c s b d X u dir ≤ W dir * P := by
    filter_upwards [openingFibre_stopped_norm_le I hR hl s hAge hKey a χm hχ₁] with dir hdir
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
          hAge (openingMass_eq q.1 s hKey) hn hm (hGap dir)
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

/-- At the matched opening the reference sharp band has zero frequency
defect, and its omitted optical diagonal has the stopped time bound. -/
theorem openingPromptCartesian_diag_le (a : Component)
    (b d : ℝ) (X : Space3) {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    let v := cartesianModulation d X (openingPromptCartesian I hR hl s hAge hKey a)
    (⟪v, (1 - cartesianOpening c s b) v⟫_ℂ).re ≤
      (if a = sc then 1 else 0) *
        openingPromptTimeBudget I hR hl s hAge hKey hχ.continuous.measurable hχ₁ n margin := by
  dsimp only
  rw [cartesian_old_diag_eq, openingPrompt_frequencyDefect_zero, zero_add]
  exact openingPrompt_earlyTail_le I hR hl s hAge hKey a b d X hχ hχ₁ hn hm hGap

private theorem oldOptical_diag_le_of_reference (c : Constants) (s : IdleLaw.Setting)
    (b d : ℝ) (X : Space3) (u : PhysicalModes.E) (weight : ℂ)
    (reference : Component → CartesianCoefficients) (P : ℝ)
    (hEarly : ∀ a, (∫ dir, shiftedEarlyTail c s b d X (reference a) dir ∂solid) ≤
      (if a = sc then 1 else 0) * P) :
    let uC : Component → CartesianCoefficients := fun a => u a
    let v := physicalModulation d X u
    (⟪v, (1 - openingOptical c s b) v⟫_ℂ).re ≤
      (∑ a, oldFrequencyDefect c s (uC a)) +
      2 * (∑ a, ‖uC a - weight • reference a‖ ^ 2) +
      2 * ‖weight‖ ^ 2 * P := by
  dsimp only
  let v := physicalModulation d X u
  have hSum : (∑ a : Component, (if a = sc then 1 else 0) * (2 * ‖weight‖ ^ 2 * P)) =
      2 * ‖weight‖ ^ 2 * P := by
    rw [Finset.sum_eq_single sc]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum, ← hSum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  change (⟪v a, v a - openingOptical c s b v a⟫_ℂ).re ≤ _
  rw [openingOptical_apply]
  let z : CartesianCoefficients := u a
  change (⟪cartesianModulation d X z, (1 - cartesianOpening c s b)
    (cartesianModulation d X z)⟫_ℂ).re ≤
    (oldFrequencyDefect c s z + 2 * ‖z - weight • reference a‖ ^ 2) +
      (if a = sc then 1 else 0) * (2 * ‖weight‖ ^ 2 * P)
  rw [cartesian_old_diag_eq, add_assoc]
  apply add_le_add le_rfl
  refine (shiftedEarlyTail_le_cartesianComparison c s b d X z
    (weight • reference a)).trans (add_le_add le_rfl ?_)
  rw [integral_congr_ae (shiftedEarlyTail_smul_ae c s b d X _ weight), integral_const_mul]
  have h := mul_le_mul_of_nonneg_left
    (hEarly a)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg ‖weight‖))
  change 2 * (‖weight‖ ^ 2 * (∫ dir, shiftedEarlyTail c s b d X
    (reference a) dir ∂solid)) ≤ (if a = sc then 1 else 0) * (2 * ‖weight‖ ^ 2 * P)
  convert h using 1 <;> ring

/-- The attained old-row comparison is measured componentwise on the
original Cartesian carrier. Only the reference itself is monopolar. -/
def reachedOpeningBudget (u : PhysicalModes.E) (weight : ℂ)
    {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ) : ℝ :=
  let uC : Component → CartesianCoefficients := fun a => u a
  (∑ a, oldFrequencyDefect c s (uC a)) +
    2 * (∑ a, ‖uC a - weight • openingPromptCartesian I hR hl s hAge hKey a‖ ^ 2) +
    2 * ‖weight‖ ^ 2 * openingPromptTimeBudget I hR hl s hAge hKey hχ hχ₁ n margin

/-- The exact old physical diagonal is bounded by the reached Cartesian
comparison and the literal prompt allowance. The other old components
retain their comparison errors and their original frequency losses. -/
theorem oldOptical_diag_le_reachedOpeningBudget
    (b d : ℝ) (X : Space3) (u : PhysicalModes.E) (weight : ℂ)
    {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v) :
    let v := physicalModulation d X u
    (⟪v, (1 - openingOptical c s b) v⟫_ℂ).re ≤
      reachedOpeningBudget I hR hl s hAge hKey u weight hχ.continuous.measurable hχ₁ n margin := by
  exact oldOptical_diag_le_of_reference c s b d X u weight
    (openingPromptCartesian I hR hl s hAge hKey) _
    (fun a => openingPrompt_earlyTail_le I hR hl s hAge hKey a b d X hχ hχ₁ hn hm hGap)


variable (x) (H : Harmonics)

local notation "K" => openingWaveCombine x H s

/-- The native count budget retains every spectator contraction. -/
def reachedOpeningCountBudget (d : ℝ) (X : Space3) (v : (K).total.E) (count : ℕ)
    (weight : FibreIndex physicalModel count → ℂ)
    {χ : Wave} (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ) : ℝ :=
  ∑' i, reachedOpeningBudget I hR hl s hAge hKey
    (frozenOldFibre x H s d X v count i) (weight i) hχ hχ₁ n margin

/-- The original old count generator sums the physical prompt prices
and the reached comparisons before any spectator is discarded. -/
theorem oldMarginGenerator_diag_le_reachedOpeningCountBudget (b d : ℝ) (X : Space3)
    (v : (K).total.E) (count : ℕ) (weight : FibreIndex physicalModel count → ℂ)
    {χ : Wave} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) {margin : ℝ} (hm : 0 < margin)
    (hGap : ∀ dir v, v ∈ stoppedCrossingWindow s →
      stoppedThreshold c s b d X dir - ⟪centre q.1, dir.val⟫_ℝ + margin ≤ stoppedCenter s v)
    (hSum : Summable fun i => reachedOpeningBudget I hR hl s hAge hKey
      (frozenOldFibre x H s d X v count i) (weight i) hχ.continuous.measurable hχ₁ n margin) :
    let w := physicalInputCoordinates x H s v count
    (⟪w, oldMarginGenerator c s b count w⟫_ℂ).re ≤
      reachedOpeningCountBudget (x := x) I hR hl s hAge hKey H d X v count weight hχ.continuous.measurable hχ₁
        n margin := by
  dsimp only
  have hDiag := hasSum_oldMarginGenerator_diag c s b count (physicalInputCoordinates x H s v count)
  rw [← hDiag.tsum_eq]
  apply hDiag.summable.tsum_le_tsum _ hSum
  intro i
  have h := oldOptical_diag_le_reachedOpeningBudget I hR hl s hAge hKey b d X
    (frozenOldFibre x H s d X v count i) (weight i) hχ hχ₁ hn hm hGap
  simpa only [frozenOldFibre, LinearIsometryEquiv.apply_symm_apply] using h



end QG.Scalar.Evaporation.ClockJoinStoppedPromptOpening
