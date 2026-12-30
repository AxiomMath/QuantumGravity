import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinPhysicalOpticalMargins
import QG.Canonical.BlackHoles.Precut
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

/-! Exact one-body support properties of the original opening taper in
the physical Cartesian and radial frequency coordinates. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic QG.Scalar.Scattering
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Evaporation.ClockJoinOpticalBandSupport

open ClockJoinCoherentCoordinates ClockJoinPhysicalOpticalMargins
open private fubini_fibre_ae from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOpticalModulation
open private smoothDatedLine from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCartesianIntensity
open private ampCoordinates from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
open private cartesianAmp productCut_fubini from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalWaveProjection
open private physicalTaper_measurable physicalTaper_bound from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalSpeedCut
open private length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private nearestScale_one_le from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonResidualSupport

/-- A multiplier that vanishes on a Cartesian row still annihilates its
radial fibres in the original solid-angle measure and physical units. -/
private theorem radialFibre_weighted_zero {L : ℝ} (hL : 0 < L) (u : CartesianCoefficients)
    {w : ℝ → ℂ} (hw : Measurable w)
    (hz : ∀ᵐ p ∂volume, w (L * ‖p‖) * u p = 0) :
    let f := fun ω => (lineDilation hL).symm (radialFubini solid (radialChart u) ω)
    ∀ᵐ ω ∂solid, ∀ᵐ k ∂volume, w k * f ω k = 0 := by
  have hMeas : MeasurableSet {p : Space3 | w (L * ‖p‖) * u p = 0} :=
    measurableSet_eq_fun
      ((hw.comp (measurable_const.mul continuous_norm.measurable)).mul
        (Lp.stronglyMeasurable u).measurable) measurable_const
  have hPolar := (ae_momentum_radial_iff hMeas).mp hz
  have hRadial : ∀ᵐ p ∂(RadialMeasure), w (L * p.2) * radialChart u p = 0 := by
    filter_upwards [radialChart_ae u, hPolar] with p hp hh
    rw [hp]
    by_cases hr : 0 < p.2
    · have hω : ‖(p.1 : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
      have hNorm : ‖p.2 • (p.1 : Space3)‖ = p.2 := by
        rw [norm_smul, hω, Real.norm_of_nonneg hr.le, mul_one]
      have he := hh hr
      rw [hNorm] at he
      simp only [radialCoefficient, hr, ite_true, mul_left_comm (w (L * p.2)), he, mul_zero]
    · simp [radialCoefficient, hr]
  dsimp only
  filter_upwards [fubini_fibre_ae u, Measure.ae_ae_of_ae_prod hRadial] with ω hf hz
  let g : LineL2 := radialFubini solid (radialChart u) ω
  have hg : ∀ᵐ t ∂volume, w (L * t) * g t = 0 := by
    filter_upwards [hf, hz] with t ht hzt
    change g t = radialChart u (ω, t) at ht
    rw [ht]
    exact hzt
  have hScaled := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_pos.mpr hL).ne').ae hg
  filter_upwards [lineDilation_symm_ae hL g, hScaled] with k hk hWeight
  change w (L * (L⁻¹ * k)) * g (L⁻¹ * k) = 0 at hWeight
  change w k * (lineDilation hL).symm g k = 0
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hWeight
  rw [hk, mul_left_comm (w k), hWeight, mul_zero]

private theorem smoothDatedLine_eq_zero {χ : ℝ → ℝ}
    (hc : positiveBand (fun k => (χ k : ℂ))) (hχ : ∀ k, χ k ∈ Icc 0 1)
    (a b : ℝ) (f : LineL2) (hf : ∀ᵐ k ∂volume, (χ k : ℂ) * f k = 0) :
    smoothDatedLine hc hχ a b f = 0 := by
  let hm := physicalTaper_measurable hc
  let hb := physicalTaper_bound hχ
  have hTaper : lineTaper hm hb (lineDate (-b) f) = 0 := by
    apply Lp.ext
    filter_upwards [lineTaper_ae hm hb (lineDate (-b) f), lineDate_ae (-b) f,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hf] with k ht hd h0 hk
    rw [ht, hd, h0, mul_left_comm (χ k : ℂ), hk, mul_zero]
    rfl
  change lineDate b (speedOperator hm hb a (lineDate (-b) f)) = 0
  simp only [speedOperator, mul_apply_eq_comp, QG.Scalar.Microscopic.timeWindow, ContinuousLinearMap.comp_apply,
    hTaper, map_zero]

/-- The dated opening in Cartesian momentum coordinates. -/
abbrev cartesianOpening (c : Constants) (s : IdleLaw.Setting) (b : ℝ) :=
  cartesianRadialOperator (scaledLineCut (length_pos c)
    (smoothDatedLine (openingFrequency_taper s).1 (openingFrequency_taper s).2
      (r s.1 ^ (9 / 4 : ℝ)) b))

/-- The actual smooth opening annihilates a Cartesian row that is zero
at almost every momentum at which the opening frequency taper is nonzero. -/
theorem cartesianOpening_eq_zero (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (u : CartesianCoefficients)
    (hu : ∀ᵐ p ∂volume, openingFrequency s (frequency c p) ≠ 0 → u p = 0) :
    cartesianOpening c s b u = 0 := by
  let hL := length_pos c
  let hc := (openingFrequency_taper s).1
  let hχ := (openingFrequency_taper s).2
  let T := scaledLineCut hL (smoothDatedLine hc hχ (r s.1 ^ (9 / 4 : ℝ)) b)
  let g := radialFubini solid (radialChart u)
  have hWeight : ∀ᵐ p ∂volume, (openingFrequency s (c.length * ‖p‖) : ℂ) * u p = 0 := by
    filter_upwards [hu] with p hp
    change openingFrequency s (c.length * ‖p‖) ≠ 0 → u p = 0 at hp
    by_cases h : openingFrequency s (c.length * ‖p‖) = 0
    · simp only [h, Complex.ofReal_zero, zero_mul]
    · rw [hp h, mul_zero]
  have hFibre : ∀ᵐ ω ∂solid, T (g ω) = 0 := by
    filter_upwards [radialFibre_weighted_zero hL u (physicalTaper_measurable hc) hWeight]
      with ω hω
    change lineDilation hL (smoothDatedLine hc hχ (r s.1 ^ (9 / 4 : ℝ)) b
      ((lineDilation hL).symm (g ω))) = 0
    rw [smoothDatedLine_eq_zero hc hχ _ _ _ hω, map_zero]
  have hRadial : radialProductOperator solid T (radialChart u) = 0 := by
    apply (radialFubini solid).injective
    rw [productCut_fubini, map_zero]
    apply Lp.ext
    filter_upwards [T.coeFn_compLpL (p := 2) (μ := solid) g, hFibre,
      Lp.coeFn_zero LineL2 2 solid] with ω hT hω h0
    change (T.compLpL 2 solid g) ω = (0 : Lp LineL2 2 solid) ω
    rw [hT, hω, h0]
    rfl
  change radialChart.toContinuousLinearMap.adjoint (radialProductOperator solid T (radialChart u)) = 0
  rw [hRadial, map_zero]

/-- The same literal opening effect on the complete polarization carrier. -/
abbrev physicalOpening (c : Constants) (s : IdleLaw.Setting) (b : ℝ) : Op PhysicalModes :=
  physicalSmoothCut (length_pos c) (openingFrequency_taper s).1 (openingFrequency_taper s).2
    (r s.1 ^ (9 / 4 : ℝ)) b

theorem physicalOpening_eq_zero (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (u : PhysicalModes.E)
    (hu : ∀ j, let f : CartesianCoefficients := u j
      ∀ᵐ p ∂volume, openingFrequency s (frequency c p) ≠ 0 → f p = 0) :
    physicalOpening c s b u = 0 := by
  apply PiLp.ext
  exact fun j => cartesianOpening_eq_zero c s b (u j) (hu j)

/-- The exact taper defect vanishes on almost every angular fibre of
a Cartesian row supported on the old working frequencies. -/
theorem cartesian_old_frequency_defect_zero (c : Constants) (s : IdleLaw.Setting)
    (u : CartesianCoefficients)
    (hu : ∀ᵐ p ∂volume, frequency c p ∉ QG.Canonical.Precut.oldFrequency s → u p = 0) :
    let f := fun ω => (lineDilation (length_pos c)).symm (radialFubini solid (radialChart u) ω)
    ∀ᵐ ω ∂solid, (∫ k, (1 - openingFrequency s k ^ 2) * ‖f ω k‖ ^ 2) = 0 := by
  let w : ℝ → ℂ := fun k => ((1 - openingFrequency s k ^ 2 : ℝ) : ℂ)
  have hχ := (physicalTaper_measurable (openingFrequency_taper s).1 :
    Measurable (fun k => (openingFrequency s k : ℂ)))
  have hw : Measurable w := by
    have hReal : Measurable (openingFrequency s) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using Complex.measurable_re.comp hχ
    exact (measurable_const.sub (hReal.pow_const 2)).complex_ofReal
  have hWeight : ∀ᵐ p ∂volume, w (c.length * ‖p‖) * u p = 0 := by
    filter_upwards [hu] with p hp
    by_cases h : frequency c p ∈ QG.Canonical.Precut.oldFrequency s
    · have hOne : openingFrequency s (frequency c p) = 1 := openingFrequency_working s h
      change w (frequency c p) * u p = 0
      simp [w, hOne]
    · rw [hp h, mul_zero]
  dsimp only
  filter_upwards [radialFibre_weighted_zero (length_pos c) u hw hWeight] with ω hω
  rw [← integral_zero (α := ℝ) (μ := volume) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [hω] with k hk
  rcases mul_eq_zero.mp hk with h₀ | h₀
  · have hz := Complex.ofReal_eq_zero.mp h₀
    rw [hz, zero_mul]
  · rw [h₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

/-- All polarization fibres of a row on the literal old working band
have zero frequency defect simultaneously. -/
theorem physical_old_frequency_defect_zero (c : Constants) (s : IdleLaw.Setting)
    (u : PhysicalModes.E)
    (hu : ∀ j, let f : CartesianCoefficients := u j
      ∀ᵐ p ∂volume, frequency c p ∉ QG.Canonical.Precut.oldFrequency s → f p = 0) :
    let f := fun (j : Component) ω => (lineDilation (length_pos c)).symm
      (radialFubini solid (radialChart (u j)) ω)
    ∀ᵐ ω ∂solid, ∀ j, (∫ k, (1 - openingFrequency s k ^ 2) * ‖f j ω k‖ ^ 2) = 0 :=
  ae_all_iff.mpr fun j => cartesian_old_frequency_defect_zero c s (u j) (hu j)

/-- The old support condition on amplitude representatives passes to the
physical coordinates used by the installed merge. -/
theorem old_amplitude_frequency_defect_zero (c : Constants) (s : IdleLaw.Setting)
    {a : Amp} (ha : Amplitude a)
    (hs : ∀ᵐ p ∂volume, frequency c p ∉ QG.Canonical.Precut.oldFrequency s → ∀ i, a p i = 0) :
    let f := fun (i : Component) ω => (lineDilation (length_pos c)).symm
      (radialFubini solid (radialChart (ampCoordinates ⟨a, ha⟩ i)) ω)
    ∀ᵐ ω ∂solid, ∀ i, (∫ k, (1 - openingFrequency s k ^ 2) * ‖f i ω k‖ ^ 2) = 0 := by
  apply physical_old_frequency_defect_zero
  intro i
  change ∀ᵐ p ∂volume, frequency c p ∉ QG.Canonical.Precut.oldFrequency s →
    cartesianAmp ha i p = 0
  filter_upwards [hs, (ha.1 i).coeFn_toLp] with p hp he hmiss
  exact he.trans (hp hmiss i)

/-- On the old working frequencies the omitted Cartesian diagonal
equals the original before-threshold time tail. -/
theorem cartesian_old_omitted_intensity (c : Constants) (s : IdleLaw.Setting) (b : ℝ)
    (u : CartesianCoefficients)
    (hu : ∀ᵐ p ∂volume, frequency c p ∉ QG.Canonical.Precut.oldFrequency s → u p = 0) :
    let f := fun ω => (lineDilation (length_pos c)).symm (radialFubini solid (radialChart u) ω)
    (⟪u, (1 - cartesianOpening c s b) u⟫_ℂ).re =
      ∫ ω, (∫ t in Iic (r s.1 ^ (9 / 4 : ℝ) + b),
        ‖Driven.Bplus (fun k => (openingFrequency s k : ℂ) * f ω k) t‖ ^ 2) ∂solid := by
  dsimp only
  rw [ClockJoinCartesianIntensity.cartesian_smooth_omitted_intensity
    (length_pos c) (openingFrequency_taper s).1 (openingFrequency_taper s).2]
  apply integral_congr_ae
  filter_upwards [cartesian_old_frequency_defect_zero c s u hu] with ω hω
  rw [hω, zero_add]

open QG.Canonical.BodyPlacement (nearestScale markerBand partnerBand occupiedBands)

private theorem nearestScale_le_sixteen_mul {m : ℝ} (hm : 1 ≤ m) :
    nearestScale m ≤ 16 * m := by
  let q := Real.sqrt (Real.sqrt m)
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm)
  have hq4 : q ^ 4 = m := by
    dsimp [q]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg m),
      Real.sq_sqrt (zero_le_one.trans hm)]
  have hq3 : q ^ 3 ≤ m := by
    rw [← hq4, pow_succ q 3]
    exact le_mul_of_one_le_right (by positivity) hq
  have hdist := (abs_le.mp (QG.Scalar.Binding.nearestScale_distance_le hm)).2
  change nearestScale m - m ≤ 15 * q ^ 3 at hdist
  linarith only [hdist, hq3]

private theorem markerBand_lower {a k : ℝ} (ha : 1 ≤ a) (hk : k ∈ markerBand a) :
    (1 / 2 : ℝ) * a ^ (-3 / 5 : ℝ) ≤ k := by
  have hapos : 0 < a := zero_lt_one.trans_le ha
  change (∃ copy : Bool, Body.marker a copy k ≠ 0) ∨ Body.secondMarker a k at hk
  rcases hk with ⟨copy, hk⟩ | hk
  · let δ := if copy then a ^ (-3 / 4 : ℝ) / 2 else 0
    have hδ : 0 ≤ δ := by
      cases copy
      · exact le_rfl
      · exact div_nonneg (Real.rpow_nonneg hapos.le _) (by norm_num)
    let B := a ^ (3 / 4 : ℝ)
    have hB : 0 < B := Real.rpow_pos_of_pos hapos _
    have hInv : B * a ^ (-3 / 4 : ℝ) = 1 := by
      dsimp [B]
      rw [← Real.rpow_add hapos, show (3 / 4 + -3 / 4 : ℝ) = 0 by norm_num,
        Real.rpow_zero]
    change baseBump (20 * B * (k - a ^ (-1 / 2 : ℝ) - δ)) ≠ 0 at hk
    have hb : |20 * B * (k - a ^ (-1 / 2 : ℝ) - δ)| < 1 := by
      by_contra! hn
      exact hk (ite_eq_right (not_lt_of_ge hn))
    have hlo : -(a ^ (-3 / 4 : ℝ)) / 20 < k - a ^ (-1 / 2 : ℝ) - δ := by
      apply (mul_lt_mul_iff_right₀ (show 0 < 20 * B by positivity)).mp
      have he : (20 * B) * (-(a ^ (-3 / 4 : ℝ)) / 20) = -1 := by
        calc
          _ = -(B * a ^ (-3 / 4 : ℝ)) := by ring
          _ = _ := by rw [hInv]
      rw [he]
      exact (abs_lt.mp hb).1
    have hsmall := Real.rpow_le_rpow_of_exponent_le ha
      (show (-3 / 4 : ℝ) ≤ -1 / 2 by norm_num)
    have hmiddle := Real.rpow_le_rpow_of_exponent_le ha
      (show (-3 / 5 : ℝ) ≤ -1 / 2 by norm_num)
    linarith only [hlo, hδ, hsmall, hmiddle,
      Real.rpow_nonneg hapos.le (-3 / 4)]
  · change |k - a ^ (-3 / 5 : ℝ)| ≤ a ^ (-3 / 5 : ℝ) / 30 at hk
    linarith only [(abs_le.mp hk).1, Real.rpow_nonneg hapos.le (-3 / 5)]

/-- At sufficiently large dyads the literal high filling, markers,
hard shell and partner all lie above the top of the opening taper.
The dyad cutoff is uniform in the setting and all allowed mass and
partner constants. -/
theorem high_occupiedBands_disjoint_eventually :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ m C : ℝ, threshold s < m → m ≤ 6 * r j →
        0 < C → C ≤ r j ^ (1 / 10 : ℝ) →
        Disjoint (occupiedBands s m C) (tsupport (openingFrequency s)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow (p : ℝ) (hp : 0 < p) := (tendsto_rpow_atTop hp).comp hr
  filter_upwards [openingFrequency_support_eventually (ε := 1 / 8) (by norm_num),
    (hpow (1 / 4) (by norm_num)).eventually_ge_atTop 96,
    (hpow (1 / 8) (by norm_num)).eventually_gt_atTop 2,
    (hpow (9 / 10) (by norm_num)).eventually_ge_atTop 25]
    with j hTaper hScale hGap hHard s hs m C hm hmTop hC hCTop
  have hSupp := hTaper s hs
  subst j
  simp only [Function.comp_apply] at hScale hGap hHard
  let R := r s.1
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let a := nearestScale m
  have ha : 1 ≤ a := nearestScale_one_le
    ((Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le)
  have haTop : a ≤ R ^ (5 / 4 : ℝ) := by
    calc
      a ≤ 16 * m := nearestScale_le_sixteen_mul
        ((Real.one_le_rpow hR (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le)
      _ ≤ 96 * R := by linarith only [hmTop]
      _ ≤ R * R ^ (1 / 4 : ℝ) := by
        rw [mul_comm (96 : ℝ)]
        exact mul_le_mul_of_nonneg_left hScale hRpos.le
      _ = R ^ (5 / 4 : ℝ) := by
        nth_rw 1 [← Real.rpow_one R]
        rw [← Real.rpow_add hRpos]
        congr 1
        norm_num
  have hSoft : R ^ (-3 / 4 : ℝ) ≤ a ^ (-3 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) haTop
      (show (-3 / 5 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hRpos.le, show (5 / 4 * (-3 / 5) : ℝ) = -3 / 4 by norm_num] at h
    exact h
  have hHalf : (1 / 2 : ℝ) * R ^ (-3 / 4 : ℝ) ≤ 1 := by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hR
      (show (-3 / 4 : ℝ) ≤ 0 by norm_num)]
  have hFloor {k : ℝ} (hk : k ∈ occupiedBands s m C) :
      (1 / 2 : ℝ) * R ^ (-3 / 4 : ℝ) ≤ k := by
    rw [occupiedBands, ite_eq_left hm] at hk
    rcases hk with ((hf | hmark) | hh) | hp
    · have hflo := Real.rpow_le_rpow_of_exponent_le ha
        (show (-3 / 5 : ℝ) ≤ -2 / 5 by norm_num)
      have hf' : a ^ (-2 / 5 : ℝ) ≤ k := hf.1
      linarith only [hSoft, hflo, hf', Real.rpow_nonneg hRpos.le (-3 / 4)]
    · exact (mul_le_mul_of_nonneg_left hSoft (by norm_num)).trans (markerBand_lower ha hmark)
    · have hlo : m / 25 < k := hh.1
      change R ^ (9 / 10 : ℝ) < m at hm
      exact hHalf.trans (by linarith only [hlo, hm, hHard])
    · have hlo : R ^ (2 / 5 : ℝ) / C ≤ k := hp.1
      have hC' := hCTop.trans (Real.rpow_le_rpow_of_exponent_le hR
        (show (1 / 10 : ℝ) ≤ 2 / 5 by norm_num))
      exact hHalf.trans (((le_div_iff₀ hC).2 (by simpa only [one_mul] using hC')).trans hlo)
  have hThresh : R ^ (-1 + 1 / 8 : ℝ) < (1 / 2 : ℝ) * R ^ (-3 / 4 : ℝ) := by
    have h := mul_lt_mul_of_pos_left hGap (Real.rpow_pos_of_pos hRpos (-1 + 1 / 8))
    change R ^ (-1 + 1 / 8 : ℝ) * 2 < R ^ (-1 + 1 / 8 : ℝ) * R ^ (1 / 8 : ℝ) at h
    rw [← Real.rpow_add hRpos, show (-1 + 1 / 8 + 1 / 8 : ℝ) = -3 / 4 by norm_num] at h
    linarith only [h]
  exact Set.disjoint_left.mpr fun k hk ht => (hThresh.trans_le (hFloor hk)).not_ge (hSupp ht).2

/-- A supported Cartesian row from any of the high occupied bands
is killed at every date, uniformly over the allowed dyads. -/
theorem cartesianOpening_high_occupiedBands_eventually (c : Constants) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ m C : ℝ, threshold s < m → m ≤ 6 * r j →
        0 < C → C ≤ r j ^ (1 / 10 : ℝ) →
        ∀ (b : ℝ) (u : CartesianCoefficients),
          (∀ᵐ p ∂volume, u p ≠ 0 → frequency c p ∈ occupiedBands s m C) →
          cartesianOpening c s b u = 0 := by
  filter_upwards [high_occupiedBands_disjoint_eventually] with j hj s hs m C hm hM hC hCTop b u hu
  apply cartesianOpening_eq_zero
  filter_upwards [hu] with p hp ht
  by_contra hz
  exact Set.disjoint_left.mp (hj s hs m C hm hM hC hCTop) (hp hz)
    (subset_tsupport _ ht)

/-- Uniform high-band annihilation on the complete polarization carrier.
The premise is on the actual row in Cartesian coordinates. -/
theorem physicalOpening_high_occupiedBands_eventually (c : Constants) :
    ∀ᶠ j : ℕ in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ m C : ℝ, threshold s < m → m ≤ 6 * r j →
        0 < C → C ≤ r j ^ (1 / 10 : ℝ) →
        ∀ (b : ℝ) (u : PhysicalModes.E),
          (∀ i, let f : CartesianCoefficients := u i
            ∀ᵐ p ∂volume, f p ≠ 0 → frequency c p ∈ occupiedBands s m C) →
          physicalOpening c s b u = 0 := by
  filter_upwards [cartesianOpening_high_occupiedBands_eventually c]
    with j hj s hs m C hm hM hC hCTop b u hu
  apply PiLp.ext
  exact fun i => hj s hs m C hm hM hC hCTop b (u i) (hu i)

end QG.Scalar.Evaporation.ClockJoinOpticalBandSupport
