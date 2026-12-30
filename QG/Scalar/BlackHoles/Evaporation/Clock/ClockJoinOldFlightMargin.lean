import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalBandSupport
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.AngularLineFourier

/-! The old flight margin at the literal opening date, and its
one-body time-tail estimate against a stopped-train reference. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Scattering
open scoped InnerProductSpace Topology

namespace QG.Scalar.Evaporation.ClockJoinOldFlightMargin

open ClockJoinOpticalBandSupport ClockJoinOpticalModulation ClockJoinOpticalMargins
open ClockJoinCartesianIntensity ClockJoinPhysicalModulation
open private length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private physicalTaper_measurable physicalTaper_bound taperedIntegrable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private taper_memLp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveTimeProjection
open private norm_line_squared from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.WaveLineTransport
open private shifted_tails from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation
open private taperedBplus_sq_integrable_norm from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinLineIntensity

/-- The smallest literal flight distance for crossing coordinates
through the final old crossing window. -/
def oldFlightFloor (s : IdleLaw.Setting) : ℝ :=
  M (tag s) * (r s.1 ^ (3 / 2 : ℝ) - r s.1)

theorem oldFlightFloor_le_distance (s : IdleLaw.Setting) (hM : 0 ≤ M (tag s))
    {v : ℝ} (hv : v ≤ last (tag s) + r s.1) :
    oldFlightFloor s ≤ opens s - M (tag s) * v := by
  calc
    oldFlightFloor s = opens s - M (tag s) * (last (tag s) + r s.1) := by
      unfold oldFlightFloor opens
      ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hv hM) _

/-- A fixed positive fitted-mass floor leaves an old flight margin of
order R^(5/2). It exceeds the opening threshold plus any fixed linear
allowance, uniformly among settings in the dyad. -/
theorem oldFlightFloor_eventually {κ : ℝ} (hκ : 0 < κ) (K : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      κ * r j ≤ M (tag s) →
      r j ^ (9 / 4 : ℝ) + K * r j < (κ / 2) * r j ^ (5 / 2 : ℝ) ∧
        (κ / 2) * r j ^ (5 / 2 : ℝ) ≤ oldFlightFloor s := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow (p : ℝ) (hp : 0 < p) := (tendsto_rpow_atTop hp).comp hr
  filter_upwards [(hpow (1 / 2) (by norm_num)).eventually_ge_atTop 2,
    (hpow (1 / 4) (by norm_num)).eventually_gt_atTop (4 / κ),
    (hpow (5 / 4) (by norm_num)).eventually_ge_atTop K]
    with j hjHalf hjGap hjLin s hs hM
  subst j
  simp only [Function.comp_apply] at hjHalf hjGap hjLin
  let R := r s.1
  have hR : 0 < R := by dsimp [R]; unfold r; positivity
  have hAdd (a b : ℝ) := Real.rpow_add hR a b
  have hScale : 2 * R ≤ R ^ (3 / 2 : ℝ) := calc
    _ ≤ R ^ (1 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right hjHalf hR.le
    _ = _ := by
      nth_rw 2 [← Real.rpow_one R]
      rw [← hAdd]
      congr 1
      norm_num
  have hLin : K * R ≤ R ^ (9 / 4 : ℝ) := calc
    _ ≤ R ^ (5 / 4 : ℝ) * R := mul_le_mul_of_nonneg_right hjLin hR.le
    _ = _ := by
      nth_rw 2 [← Real.rpow_one R]
      rw [← hAdd]
      congr 1
      norm_num
  have hκGap : (2 : ℝ) < (κ / 2) * R ^ (1 / 4 : ℝ) := by
    have h := (div_lt_iff₀ hκ).mp hjGap
    linarith only [h]
  have hGap : 2 * R ^ (9 / 4 : ℝ) < (κ / 2) * R ^ (5 / 2 : ℝ) := calc
    _ < (κ / 2 * R ^ (1 / 4 : ℝ)) * R ^ (9 / 4 : ℝ) :=
      mul_lt_mul_of_pos_right hκGap (Real.rpow_pos_of_pos hR _)
    _ = _ := by
      rw [mul_assoc, ← hAdd, show (1 / 4 + 9 / 4 : ℝ) = 5 / 2 by norm_num]
  refine ⟨by linarith only [hGap, hLin], ?_⟩
  have hMpos : 0 ≤ M (tag s) := (mul_pos hκ hR).le.trans hM
  calc
    (κ / 2) * R ^ (5 / 2 : ℝ) = (κ * R) * ((1 / 2) * R ^ (3 / 2 : ℝ)) := by
      rw [show R ^ (5 / 2 : ℝ) = R * R ^ (3 / 2 : ℝ) from by
        rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, hAdd, Real.rpow_one]]
      ring
    _ ≤ oldFlightFloor s :=
      mul_le_mul hM (by linarith only [hScale]) (by positivity) hMpos

/-- A date and a short delay of size R, together with free and spatial
phase parameters of size R, stay below every reference flight distance.
The momentum phase is bounded in each original solid-angle direction. -/
theorem oldFlight_threshold_lt_eventually (c : Constants) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      κ * r j ≤ M (tag s) →
      ∀ (b δ d : ℝ) (X : Space3), |b| ≤ r j → |δ| ≤ r j →
        |d| ≤ r j → ‖X‖ ≤ r j → ∀ ω : Angle,
          r j ^ (9 / 4 : ℝ) + (b + δ) - opticalShift c.length d X ω < oldFlightFloor s := by
  filter_upwards [oldFlightFloor_eventually hκ (2 + 2 / c.length)]
    with j hj s hs hM b δ d X hb hδ hd hX ω
  have hPhase : |opticalShift c.length d X ω| ≤ (2 / c.length) * r j := by
    refine (opticalShift_abs_le (length_pos c) d X ω).trans ?_
    rw [show (2 / c.length) * r j = (r j + r j) / c.length by ring]
    exact div_le_div_of_nonneg_right (add_le_add hd hX) (length_pos c).le
  have hUpper : r j ^ (9 / 4 : ℝ) + (b + δ) - opticalShift c.length d X ω ≤
      r j ^ (9 / 4 : ℝ) + (2 + 2 / c.length) * r j := by
    rw [add_mul, two_mul]
    linarith only [(le_abs_self b).trans hb, (le_abs_self δ).trans hδ,
      (neg_le_abs (opticalShift c.length d X ω)).trans hPhase]
  exact hUpper.trans_lt ((hj s hs hM).1.trans_le (hj s hs hM).2)

private abbrev frequencyTaper (s : IdleLaw.Setting) : Op lineHilbert :=
  lineTaper (physicalTaper_measurable (openingFrequency_taper s).1)
    (physicalTaper_bound (openingFrequency_taper s).2)

private abbrev taperedTimeLine (s : IdleLaw.Setting) : Op lineHilbert :=
  angularLineAnalysis.toLinearIsometry.toContinuousLinearMap.comp (frequencyTaper s)

private theorem taperedTimeLine_ae (s : IdleLaw.Setting) (f : LineL2) :
    taperedTimeLine s f =ᵐ[volume] Driven.Bplus (fun k => (openingFrequency s k : ℂ) * f k) := by
  let T := frequencyTaper s
  have hRep : T f =ᵐ[volume] fun k => (openingFrequency s k : ℂ) * f k :=
    lineTaper_ae _ _ f
  have hInt : Integrable (⇑(T f)) := (taperedIntegrable (openingFrequency_taper s).1.2.1
    (taper_memLp (physicalTaper_measurable (openingFrequency_taper s).1)
      (physicalTaper_bound (openingFrequency_taper s).2) f)).congr hRep.symm
  refine (angularLineAnalysis_Bplus (T f) hInt).trans (ae_of_all _ fun t => ?_)
  unfold Driven.Bplus
  congr 1
  exact integral_congr_ae (hRep.mono fun k hk => congrArg (cis (t * k) * ·) hk)

/-- The inverse-dilated radial fibre in physical frequency units. -/
abbrev physicalLineFibre (c : Constants) (u : CartesianCoefficients) (ω : Angle) : LineL2 :=
  (lineDilation (length_pos c)).symm (radialFubini solid (radialChart u) ω)

/-- Tapered time coordinates on the original solid-angle and radial
Lebesgue space. A stopped-train reference lives in this space. -/
abbrev TimeFibres := Lp LineL2 2 solid

def oldTaperedTime (c : Constants) (s : IdleLaw.Setting) (u : CartesianCoefficients) : TimeFibres :=
  let A := (taperedTimeLine s).comp
    (lineDilation (length_pos c)).symm.toLinearIsometry.toContinuousLinearMap
  A.compLpL 2 solid (radialFubini solid (radialChart u))

theorem oldTaperedTime_fibre_ae (c : Constants) (s : IdleLaw.Setting) (u : CartesianCoefficients) :
    ∀ᵐ ω ∂solid, ∀ᵐ t ∂volume,
      oldTaperedTime c s u ω t =
        Driven.Bplus (fun k => (openingFrequency s k : ℂ) * physicalLineFibre c u ω k) t := by
  let A := (taperedTimeLine s).comp
    (lineDilation (length_pos c)).symm.toLinearIsometry.toContinuousLinearMap
  filter_upwards [A.coeFn_compLpL (p := 2) (μ := solid) (radialFubini solid (radialChart u))]
    with ω hω
  change oldTaperedTime c s u ω = taperedTimeLine s (physicalLineFibre c u ω) at hω
  rw [hω]
  exact taperedTimeLine_ae s _

private theorem earlyTail_integrable (c : Constants) (s : IdleLaw.Setting)
    (u : CartesianCoefficients) (a : ℝ) :
    Integrable (fun ω => ∫ t in Iic a,
      ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * physicalLineFibre c u ω k) t‖ ^ 2) solid := by
  have hFull := (Lp.memLp (oldTaperedTime c s u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hLate := cartesian_kept_tail_integrable (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 a u
  dsimp only at hLate
  apply (hFull.sub hLate).congr
  filter_upwards [oldTaperedTime_fibre_ae c s u] with ω hω
  let w := fun t => ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * physicalLineFibre c u ω k) t‖ ^ 2
  have hInt := (taperedBplus_sq_integrable_norm (openingFrequency_taper s).1
    (openingFrequency_taper s).2 (physicalLineFibre c u ω)).1
  have hNorm : ‖oldTaperedTime c s u ω‖ ^ 2 = ∫ t, w t := by
    rw [norm_line_squared]
    exact integral_congr_ae (hω.mono fun _ ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)
  change ‖oldTaperedTime c s u ω‖ ^ 2 - (∫ t in Ioi a, w t) = ∫ t in Iic a, w t
  rw [hNorm, ← integral_add_compl measurableSet_Ioi hInt, compl_Ioi, add_sub_cancel_left]

private theorem norm_timeFibres_squared (u : TimeFibres) :
    ‖u‖ ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂solid := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (ae_of_all _ fun ω => (norm_sq_eq_re_inner (𝕜 := ℂ) (u ω)).symm)

private theorem earlyTail_le_line_distance (s : IdleLaw.Setting) (a : ℝ)
    (f g ref : LineL2)
    (hg : g =ᵐ[volume] Driven.Bplus (fun k => (openingFrequency s k : ℂ) * f k))
    (hRef : ∀ᵐ t ∂volume, t ≤ a → ref t = 0) :
    (∫ t in Iic a, ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * f k) t‖ ^ 2) ≤
      ‖g - ref‖ ^ 2 := by
  rw [norm_line_squared]
  have hEq : (∫ t in Iic a, ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * f k) t‖ ^ 2) =
      ∫ t in Iic a, ‖(g - ref : LineL2) t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hg, ae_restrict_of_ae hRef,
      ae_restrict_of_ae (Lp.coeFn_sub g ref), ae_restrict_mem measurableSet_Iic]
      with t hgt hrt hSub ht
    change (g - ref : LineL2) t = g t - ref t at hSub
    rw [hSub, hrt ht, sub_zero, hgt]
  rw [hEq]
  exact setIntegral_le_integral ((Lp.memLp (g - ref)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun _ => sq_nonneg _)

private theorem oldTimeTail_shift_ae (c : Constants) (s : IdleLaw.Setting)
    (a d : ℝ) (X : Space3) (u : CartesianCoefficients) :
    (fun ω => ∫ t in Iic a, ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) *
      physicalLineFibre c (cartesianModulation d X u) ω k) t‖ ^ 2) =ᵐ[solid]
    fun ω => ∫ t in Iic (a - opticalShift c.length d X ω),
      ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * physicalLineFibre c u ω k) t‖ ^ 2 := by
  let v := cartesianModulation d X u
  filter_upwards [lineFibre_of_cartesian_phase (length_pos c) d X u v (cartesianModulation_ae d X u)]
    with ω hPhase
  change physicalLineFibre c v ω = lineDate (opticalShift c.length d X ω)
    (physicalLineFibre c u ω) at hPhase
  change (∫ t in Iic a, ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) *
    physicalLineFibre c v ω k) t‖ ^ 2) = _
  rw [hPhase]
  exact (shifted_tails (openingFrequency s) (opticalShift c.length d X ω) a
    (physicalLineFibre c u ω)).2

/-- The old time-tail bound for the actual modulated row. The reference
is supported after every direction's displaced threshold. The reached
row enters only through the squared distance in the original angular L²
space and can have arbitrary tails. -/
theorem oldTimeTail_le_reference (c : Constants) (s : IdleLaw.Setting)
    (a d : ℝ) (X : Space3) (u : CartesianCoefficients) (ref : TimeFibres)
    (href : ∀ᵐ ω ∂solid, ∀ᵐ t ∂volume, t ≤ a - opticalShift c.length d X ω → ref ω t = 0) :
    (∫ ω, (∫ t in Iic a,
      ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) *
        physicalLineFibre c (cartesianModulation d X u) ω k) t‖ ^ 2) ∂solid) ≤
      ‖oldTaperedTime c s u - ref‖ ^ 2 := by
  let v := cartesianModulation d X u
  let g := oldTaperedTime c s u
  rw [norm_timeFibres_squared]
  apply integral_mono_ae (earlyTail_integrable c s v a)
    ((Lp.memLp (g - ref)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  filter_upwards [oldTimeTail_shift_ae c s a d X u, oldTaperedTime_fibre_ae c s u,
    href, Lp.coeFn_sub g ref] with ω hShift hFibre hSupport hSub
  change (∫ t in Iic a,
    ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * physicalLineFibre c v ω k) t‖ ^ 2) ≤
    ‖(g - ref : TimeFibres) ω‖ ^ 2
  rw [hShift, hSub]
  exact earlyTail_le_line_distance s _ _ _ _ hFibre hSupport

/-- A reference supported at the literal old flight distances controls
the corresponding optical time tail simultaneously at the two date and
charge margins. -/
theorem oldFlightTimeTail_le_reference_eventually (c : Constants) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      κ * r j ≤ M (tag s) →
      ∀ (b δ d : ℝ) (X : Space3), |b| ≤ r j → |δ| ≤ r j →
        |d| ≤ r j → ‖X‖ ≤ r j → ∀ (u : CartesianCoefficients) (ref : TimeFibres),
          (∀ᵐ ω ∂solid, ∀ᵐ t ∂volume, t < oldFlightFloor s → ref ω t = 0) →
          (∫ ω, (∫ t in Iic (r j ^ (9 / 4 : ℝ) + (b + δ)),
            ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) *
              physicalLineFibre c (cartesianModulation d X u) ω k) t‖ ^ 2) ∂solid) ≤
            ‖oldTaperedTime c s u - ref‖ ^ 2 := by
  filter_upwards [oldFlight_threshold_lt_eventually c hκ]
    with j hj s hs hM b δ d X hb hδ hd hX u ref href
  apply oldTimeTail_le_reference
  filter_upwards [href] with ω hω
  filter_upwards [hω] with t ht hle
  exact ht (hle.trans_lt (hj s hs hM b δ d X hb hδ hd hX ω))

/-- The frequency contribution to the original omitted diagonal,
evaluated on the unmodulated input. -/
def oldFrequencyDefect (c : Constants) (s : IdleLaw.Setting) (u : CartesianCoefficients) : ℝ :=
  ∫ ω, (∫ k, (1 - openingFrequency s k ^ 2) * ‖physicalLineFibre c u ω k‖ ^ 2) ∂solid

/-- The separate frequency term vanishes on the literal old working band. -/
theorem oldFrequencyDefect_eq_zero (c : Constants) (s : IdleLaw.Setting) (u : CartesianCoefficients)
    (hu : ∀ᵐ p ∂volume, frequency c p ∉ QG.Canonical.Precut.oldFrequency s → u p = 0) :
    oldFrequencyDefect c s u = 0 := by
  rw [oldFrequencyDefect, ← integral_zero (α := Angle) (μ := solid) (G := ℝ)]
  exact integral_congr_ae (cartesian_old_frequency_defect_zero c s u hu)

private theorem oldFrequencyDefect_integrable (c : Constants) (s : IdleLaw.Setting)
    (u : CartesianCoefficients) :
    Integrable (fun ω => ∫ k, (1 - openingFrequency s k ^ 2) * ‖physicalLineFibre c u ω k‖ ^ 2) solid := by
  have hFull := cartesian_omitted_kernel_integrable (length_pos c)
    (openingFrequency_taper s).1 (openingFrequency_taper s).2 0 u
  dsimp only at hFull
  apply (hFull.sub (earlyTail_integrable c s u 0)).congr
  exact ae_of_all _ fun _ => add_sub_cancel_right _ _

/-- The omitted optical diagonal retains the literal frequency defect.
Only the old time tail pays the squared stopped-train comparison. -/
theorem cartesian_old_omitted_le_reference (c : Constants) (s : IdleLaw.Setting)
    (b d : ℝ) (X : Space3) (u : CartesianCoefficients) (ref : TimeFibres)
    (href : ∀ᵐ ω ∂solid, ∀ᵐ t ∂volume,
      t ≤ r s.1 ^ (9 / 4 : ℝ) + b - opticalShift c.length d X ω → ref ω t = 0) :
    let v := cartesianModulation d X u
    (⟪v, (1 - cartesianOpening c s b) v⟫_ℂ).re ≤
      oldFrequencyDefect c s u + ‖oldTaperedTime c s u - ref‖ ^ 2 := by
  let v := cartesianModulation d X u
  let a := r s.1 ^ (9 / 4 : ℝ) + b
  have hShift := oldTimeTail_shift_ae c s a d X u
  dsimp only
  rw [cartesian_smooth_omitted_after_phase (length_pos c) (openingFrequency_taper s).1
    (openingFrequency_taper s).2 _ b d X u v (cartesianModulation_ae d X u),
    integral_add (oldFrequencyDefect_integrable c s u)
      ((earlyTail_integrable c s v a).congr hShift), ← integral_congr_ae hShift]
  exact add_le_add le_rfl (oldTimeTail_le_reference c s a d X u ref href)

/-- Uniform omitted intensity at the actual date and phase margins,
with the support and norm of the old reference as the remaining inputs. -/
theorem cartesian_old_omitted_le_flight_reference_eventually (c : Constants) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      κ * r j ≤ M (tag s) →
      ∀ (b δ d : ℝ) (X : Space3), |b| ≤ r j → |δ| ≤ r j →
        |d| ≤ r j → ‖X‖ ≤ r j → ∀ (u : CartesianCoefficients) (ref : TimeFibres),
          (∀ᵐ ω ∂solid, ∀ᵐ t ∂volume, t < oldFlightFloor s → ref ω t = 0) →
          let v := cartesianModulation d X u
          (⟪v, (1 - cartesianOpening c s (b + δ)) v⟫_ℂ).re ≤
            oldFrequencyDefect c s u + ‖oldTaperedTime c s u - ref‖ ^ 2 := by
  filter_upwards [oldFlight_threshold_lt_eventually c hκ]
    with j hj s hs hM b δ d X hb hδ hd hX u ref href
  dsimp only
  apply cartesian_old_omitted_le_reference
  filter_upwards [href] with ω hω
  filter_upwards [hω] with t ht hle
  rw [hs] at hle
  exact ht (hle.trans_lt (hj s hs hM b δ d X hb hδ hd hX ω))

end QG.Scalar.Evaporation.ClockJoinOldFlightMargin
