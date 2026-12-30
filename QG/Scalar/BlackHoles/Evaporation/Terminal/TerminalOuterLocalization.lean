import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Outer spatial localization of the positive-band terminal array in `sp:V:det`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open QG.ScalarModel (Space3 cis)

namespace QG.Scalar.Evaporation.TerminalOuterLocalization

open TerminalRadialPacketTail (detectorInterval)
open TerminalRadialWindow (Taper)

/-- The Cartesian inverse Fourier phase of a retained plane at distance `d`. -/
def cartesianPhase (x : Space3) (d : ℝ) (k : Space3) : ℝ := ⟪x, k⟫_ℝ - d * ‖k‖

/-- The physical exterior of the larger terminal shell. -/
def outerRegion (C R : ℝ) : Set Space3 := {x | (C + 2) * R ^ 3 < ‖x‖}

def direction (x : Space3) : Space3 := ‖x‖⁻¹ • x

def normalizedPhase (u : Space3) (q : ℝ) (k : Space3) : ℝ := ⟪u, k⟫_ℝ - q * ‖k‖

def phaseSlope (u : Space3) (q : ℝ) (k : Space3) : ℝ := 1 - q * (⟪k, u⟫_ℝ / ‖k‖)

theorem direction_norm {x : Space3} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem phase_normalization {x : Space3} (hx : x ≠ 0) (d : ℝ) (k : Space3) :
    cartesianPhase x d k = ‖x‖ * normalizedPhase (direction x) (d / ‖x‖) k := by
  rw [cartesianPhase, normalizedPhase, direction, real_inner_smul_left]
  field_simp [norm_ne_zero_iff.mpr hx]

private theorem norm_hasFDerivAt {k : Space3} (hk : k ≠ 0) :
    HasFDerivAt (fun p : Space3 => ‖p‖) (‖k‖⁻¹ • innerSL ℝ k) k := by
  have hsq : HasFDerivAt (fun p : Space3 => ‖p‖ ^ 2) (2 • innerSL ℝ k) k := by
    rw [← fderiv_norm_sq_apply]
    exact ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero k).hasFDerivAt
  have hn := norm_ne_zero_iff.mpr hk
  have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasFDerivAt k hsq
  have hf : Real.sqrt ∘ (fun p : Space3 => ‖p‖ ^ 2) = fun p => ‖p‖ :=
    funext fun p => Real.sqrt_sq (norm_nonneg p)
  rw [hf, Real.sqrt_sq (norm_nonneg k), two_nsmul, ← two_smul ℝ, smul_smul,
    show (1 / (2 * ‖k‖)) * 2 = ‖k‖⁻¹ by field_simp [hn]] at h
  exact h

private theorem normalizedPhase_hasFDerivAt (u : Space3) (q : ℝ) {k : Space3} (hk : k ≠ 0) :
    HasFDerivAt (normalizedPhase u q) (innerSL ℝ u - q • (‖k‖⁻¹ • innerSL ℝ k)) k :=
  (innerSL ℝ u).hasFDerivAt.sub ((norm_hasFDerivAt hk).const_mul q)

theorem normalizedPhase_directional {u k : Space3} (hu : ‖u‖ = 1) (hk : k ≠ 0) (q : ℝ) :
    fderiv ℝ (normalizedPhase u q) k u = phaseSlope u q k := by
  rw [(normalizedPhase_hasFDerivAt u q hk).fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, phaseSlope, real_inner_self_eq_norm_sq, hu, one_pow, div_eq_mul_inv]
  ring

theorem phaseSlope_lower {u : Space3} (hu : ‖u‖ = 1) {q : ℝ} (hq : 0 ≤ q) (k : Space3) :
    1 - q ≤ phaseSlope u q k := by
  have hratio : ⟪k, u⟫_ℝ / ‖k‖ ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    · rw [div_le_iff₀ (norm_pos_iff.mpr hk), one_mul]
      simpa only [hu, mul_one] using real_inner_le_norm k u
  exact sub_le_sub_left (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hq) 1

private theorem outer_parameters {C R d : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hd : d ∈ detectorInterval C R) {x : Space3} (hx : x ∈ outerRegion C R) :
    x ≠ 0 ∧ 0 ≤ d / ‖x‖ ∧ d / ‖x‖ ≤ (C + 1) / (C + 2) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hd₀ : 0 ≤ d := (by positivity : 0 ≤ R ^ (5 / 2 : ℝ) / 2).trans hd.1
  have hr : 0 < (C + 2) * R ^ 3 := by positivity
  have hx' : (C + 2) * R ^ 3 < ‖x‖ := hx
  refine ⟨norm_pos_iff.mp (hr.trans hx'), div_nonneg hd₀ (norm_nonneg _), ?_⟩
  calc
    _ ≤ ((C + 1) * R ^ 3) / ((C + 2) * R ^ 3) := div_le_div₀ (hd₀.trans hd.2) hd.2 hr hx'.le
    _ = _ := mul_div_mul_right _ _ (pow_ne_zero _ hR₀.ne')

/-- The derivative of the physical Cartesian phase in the unit direction
of the observation point is uniformly positive on the whole positive band. -/
theorem exterior_directional_gap {C R d : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hd : d ∈ detectorInterval C R) {x k : Space3} (hx : x ∈ outerRegion C R) (hk : k ≠ 0) :
    ‖x‖ / (C + 2) ≤ fderiv ℝ (cartesianPhase x d) k (direction x) := by
  obtain ⟨hx₀, hq₀, hq₁⟩ := outer_parameters hC hR hd hx
  have hs : (C + 2)⁻¹ ≤ phaseSlope (direction x) (d / ‖x‖) k := by
    have he : 1 - (C + 1) / (C + 2) = (C + 2)⁻¹ := by
      field_simp
      ring
    rw [← he]
    exact (sub_le_sub_left hq₁ 1).trans (phaseSlope_lower (direction_norm hx₀) hq₀ k)
  have h := (normalizedPhase_hasFDerivAt (direction x) (d / ‖x‖) hk).const_mul ‖x‖
  have hphase := funext (phase_normalization hx₀ d)
  rw [← hphase] at h
  rw [h.fderiv, smul_apply, smul_eq_mul, ←
    (normalizedPhase_hasFDerivAt (direction x) (d / ‖x‖) hk).fderiv,
    normalizedPhase_directional (direction_norm hx₀) hk, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- The tapered Cartesian symbol. The physical factor includes the specified
radial half-density conversion and any fixed spatial derivative, while the
inverse Cotton factor is supplied separately on the component being tested. -/
def cartesianSymbol (T : Taper) (physical cottonInv : Space3 → ℂ) (k : Space3) : ℂ :=
  (T.χ ‖k‖ : ℂ) * (physical k * cottonInv k) / Real.sqrt (2 * Real.pi)

/-- The complex physical inverse Fourier wave, at one retained distance. -/
def positionWave (A : Space3 → ℂ) (d : ℝ) (x : Space3) : ℂ :=
  (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) * ∫ k, cis (cartesianPhase x d k) * A k

/-- The normalized directional integration-by-parts operator, iterated on a
component of the actual Cartesian amplitude. -/
def transportedSymbol (u : Space3) (q : ℝ) (A : Space3 → ℂ) : ℕ → Space3 → ℂ
  | 0 => A
  | j + 1 => fun k => fderiv ℝ (fun p => (phaseSlope u q p)⁻¹ • transportedSymbol u q A j p) k u

private theorem smooth_of_smooth_on_tsupport {A : Space3 → ℂ}
    (h : ∀ k ∈ tsupport A, ContDiffAt ℝ ∞ A k) : ContDiff ℝ ∞ A := by
  refine contDiff_iff_contDiffAt.mpr fun k => ?_
  by_cases hk : k ∈ tsupport A
  · exact h k hk
  · have hzero : (fun _ : Space3 => (0 : ℂ)) =ᶠ[𝓝 k] A := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hk] with p hp
      exact (image_eq_zero_of_notMem_tsupport hp).symm
    exact contDiffAt_const.congr_of_eventuallyEq hzero.symm

theorem cartesianSymbol_support (T : Taper) (physical cottonInv : Space3 → ℂ) {lo hi : ℝ}
    (hBand : tsupport T.χ ⊆ Icc lo hi) :
    tsupport (cartesianSymbol T physical cottonInv) ⊆ {k | ‖k‖ ∈ Icc lo hi} := by
  apply closure_minimal _ (isClosed_Icc.preimage continuous_norm)
  intro k hk
  by_contra hOutside
  have hχ : T.χ ‖k‖ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOutside (hBand h))
  exact hk (by simp [cartesianSymbol, hχ])

/-- A smooth compact spectral taper away from zero makes the Cartesian
symbol smooth and compactly supported once the physical and inverse Cotton
symbols are smooth away from zero. -/
theorem cartesianSymbol_regular {T : Taper} {physical cottonInv : Space3 → ℂ} {lo hi : ℝ}
    (hlo : 0 < lo) (hBand : tsupport T.χ ⊆ Icc lo hi) (hT : ContDiff ℝ ∞ T.χ)
    (hp : ∀ k ≠ 0, ContDiffAt ℝ ∞ physical k) (hc : ∀ k ≠ 0, ContDiffAt ℝ ∞ cottonInv k) :
    ContDiff ℝ ∞ (cartesianSymbol T physical cottonInv) ∧
      HasCompactSupport (cartesianSymbol T physical cottonInv) ∧
      (0 : Space3) ∉ tsupport (cartesianSymbol T physical cottonInv) := by
  have hSupp := cartesianSymbol_support T physical cottonInv hBand
  have hzero : (0 : Space3) ∉ tsupport (cartesianSymbol T physical cottonInv) := by
    intro h
    exact hlo.not_ge (by simpa using (hSupp h).1)
  refine ⟨smooth_of_smooth_on_tsupport (fun k hk => ?_), ?_, hzero⟩
  · have hk₀ : k ≠ 0 := fun h => hzero (h ▸ hk)
    have hχ := (Complex.ofRealCLM.contDiff.comp hT).contDiffAt.comp k (contDiffAt_norm ℝ hk₀)
    exact (hχ.mul ((hp k hk₀).mul (hc k hk₀))).div_const _
  · refine (isCompact_closedBall (0 : Space3) hi).of_isClosed_subset isClosed_closure ?_
    intro k hk
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hSupp hk).2

theorem transportedSymbol_support (u : Space3) (q : ℝ) (A : Space3 → ℂ) (j : ℕ) :
    tsupport (transportedSymbol u q A j) ⊆ tsupport A := by
  induction j with
  | zero => exact subset_rfl
  | succ j hj =>
    exact (tsupport_fderiv_apply_subset ℝ u).trans ((tsupport_smul_subset_right _ _).trans hj)

private theorem reciprocalSlope_smoothAt (u : Space3) (q : ℝ) {k : Space3} (hk : k ≠ 0)
    (hne : phaseSlope u q k ≠ 0) : ContDiffAt ℝ ∞ (fun p => (phaseSlope u q p)⁻¹) k := by
  have hInner : ContDiff ℝ ∞ (fun p : Space3 => ⟪p, u⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
  have hquot := hInner.contDiffAt.div (contDiffAt_norm ℝ hk) (norm_ne_zero_iff.mpr hk)
  exact (contDiffAt_const.sub (contDiffAt_const.mul hquot)).inv hne

private theorem inverseSlope_mul_smooth {u : Space3} {q : ℝ} (hu : ‖u‖ = 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hzero : (0 : Space3) ∉ tsupport A) : ContDiff ℝ ∞ (fun p => (phaseSlope u q p)⁻¹ • A p) := by
  apply smooth_of_smooth_on_tsupport
  intro k hk
  have hk₀ : k ≠ 0 := fun he => hzero (he ▸ tsupport_smul_subset_right _ _ hk)
  have hne := ((sub_pos.mpr hq₁).trans_le (phaseSlope_lower hu hq₀ k)).ne'
  exact (reciprocalSlope_smoothAt u q hk₀ hne).smul hA.contDiffAt

private theorem transportedSymbol_smooth {u : Space3} {q : ℝ} (hu : ‖u‖ = 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hzero : (0 : Space3) ∉ tsupport A) (j : ℕ) : ContDiff ℝ ∞ (transportedSymbol u q A j) := by
  induction j with
  | zero => exact hA
  | succ j hj =>
    have h := inverseSlope_mul_smooth hu hq₀ hq₁ hj
      (fun hz => hzero (transportedSymbol_support u q A j hz))
    exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem phaseFactor_directional {u : Space3} (hu : ‖u‖ = 1) (q ρ : ℝ)
    {k : Space3} (hk : k ≠ 0) :
    fderiv ℝ (fun p => cis (ρ * normalizedPhase u q p)) k u =
      cis (ρ * normalizedPhase u q k) * (Complex.I * ((ρ * phaseSlope u q k : ℝ) : ℂ)) := by
  let F := innerSL ℝ u - q • (‖k‖⁻¹ • innerSL ℝ k)
  have hF : HasFDerivAt (normalizedPhase u q) F k := normalizedPhase_hasFDerivAt u q hk
  have hFu : F u = phaseSlope u q k := by rw [← hF.fderiv, normalizedPhase_directional hu hk]
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp k (hF.const_mul ρ)).const_mul Complex.I).cexp
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at he
  unfold cis
  rw [he.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    hFu]

private theorem norm_eq_div_of_mul_eq_neg {r : ℝ} (hr : 0 < r) {a b : ℂ}
    (h : (Complex.I * (r : ℂ)) * a = -b) : ‖a‖ = ‖b‖ / r := by
  have hn := congrArg (norm : ℂ → ℝ) h
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    norm_neg] at hn
  exact (eq_div_iff hr.ne').mpr ((mul_comm ‖a‖ r).trans hn)

private theorem directional_step {u : Space3} {q ρ : ℝ} (hu : ‖u‖ = 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) (hρ : 0 < ρ) {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (hzero : (0 : Space3) ∉ tsupport A) :
    ‖∫ k, cis (ρ * normalizedPhase u q k) * A k‖ =
      ‖∫ k, cis (ρ * normalizedPhase u q k) * transportedSymbol u q A 1 k‖ / ρ := by
  let P := fun k => cis (ρ * normalizedPhase u q k)
  let a : Space3 → ℝ := fun k => (phaseSlope u q k)⁻¹
  let g : Space3 → ℂ := a • A
  have hg : ContDiff ℝ ∞ g := inverseSlope_mul_smooth hu hq₀ hq₁ hA hzero
  have hgc : HasCompactSupport g := hAc.smul_left (f := a)
  have hgs : tsupport g ⊆ tsupport A := tsupport_smul_subset_right a A
  have hP : Continuous P := by unfold P normalizedPhase cis; fun_prop
  have hgd : Continuous (fun k => fderiv ℝ g k u) :=
    ((hg.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hgp (k : Space3) : g k * fderiv ℝ P k u = (Complex.I * (ρ : ℂ)) * (P k * A k) := by
    by_cases hk : k ∈ tsupport A
    · have hk₀ : k ≠ 0 := fun h => hzero (h ▸ hk)
      have hs := ((sub_pos.mpr hq₁).trans_le (phaseSlope_lower hu hq₀ k)).ne'
      rw [show fderiv ℝ P k u = P k * (Complex.I * ((ρ * phaseSlope u q k : ℝ) : ℂ)) from
        phaseFactor_directional hu q ρ hk₀]
      simp only [g, a, Pi.smul_apply', Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr hs]
    · simp [g, Pi.smul_apply', image_eq_zero_of_notMem_tsupport hk]
  have hdiffP : ∀ k ∈ tsupport g, DifferentiableAt ℝ P k := by
    intro k hk
    have hk₀ : k ≠ 0 := fun h => hzero (h ▸ hgs hk)
    exact (((Complex.ofRealCLM.hasFDerivAt.comp k
      ((normalizedPhase_hasFDerivAt u q hk₀).const_mul ρ)).const_mul Complex.I).cexp).differentiableAt
  have hDiffI : Integrable (fun k => g k * fderiv ℝ P k u) := by
    simp_rw [hgp]
    exact ((hP.mul hA.continuous).integrable_of_hasCompactSupport hAc.mul_left).const_mul _
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := P) (v := u)
    ((hgd.mul hP).integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ u).mul_right)
    hDiffI ((hg.continuous.mul hP).integrable_of_hasCompactSupport hgc.mul_right)
    (fun k _ => hg.differentiable (by simp) k) hdiffP
  have hcomm : (∫ k, fderiv ℝ g k u * P k) = ∫ k, P k * fderiv ℝ g k u :=
    integral_congr_ae (ae_of_all _ fun k => mul_comm (fderiv ℝ g k u) (P k))
  have hI' : (Complex.I * (ρ : ℂ)) * (∫ k, P k * A k) =
      -(∫ k, P k * fderiv ℝ g k u) := by
    calc
      _ = ∫ k, g k * fderiv ℝ P k u := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun k => (hgp k).symm)
      _ = _ := hI.trans (congrArg Neg.neg hcomm)
  have hsym : transportedSymbol u q A 1 = fun k => fderiv ℝ g k u := rfl
  rw [hsym]
  exact norm_eq_div_of_mul_eq_neg (a := ∫ k, P k * A k) (b := ∫ k, P k * fderiv ℝ g k u) hρ hI'

/-- Exact repeated directional integration by parts in Cartesian Lebesgue
measure. Compact support away from zero eliminates all boundary terms. -/
theorem directional_integral_norm {u : Space3} {q ρ : ℝ} (hu : ‖u‖ = 1) (hq₀ : 0 ≤ q)
    (hq₁ : q < 1) (hρ : 0 < ρ) {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (hzero : (0 : Space3) ∉ tsupport A) (j : ℕ) :
    ‖∫ k, cis (ρ * normalizedPhase u q k) * A k‖ =
      ‖∫ k, cis (ρ * normalizedPhase u q k) * transportedSymbol u q A j k‖ / ρ ^ j := by
  induction j with
  | zero => simp [transportedSymbol]
  | succ j hj =>
    have hSupp := transportedSymbol_support u q A j
    have hs := directional_step hu hq₀ hq₁ hρ (transportedSymbol_smooth hu hq₀ hq₁ hA hzero j)
      (hAc.of_isClosed_subset isClosed_closure hSupp) (fun h => hzero (hSupp h))
    have he : transportedSymbol u q (transportedSymbol u q A j) 1 = transportedSymbol u q A (j + 1) := rfl
    rw [he] at hs
    rw [hj, hs, div_div, pow_succ, mul_comm ρ]

theorem positionWave_continuous {A : Space3 → ℂ} (hA : Integrable A) (d : ℝ) :
    Continuous (positionWave A d) := by
  unfold positionWave
  refine continuous_const.mul (continuous_of_dominated (bound := fun k => ‖A k‖) ?_ ?_ hA.norm ?_)
  · intro x
    exact (by unfold cartesianPhase cis; fun_prop :
      Continuous (fun k => cis (cartesianPhase x d k))).aestronglyMeasurable.mul hA.aestronglyMeasurable
  · intro x
    exact .of_forall fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal]
  · exact .of_forall fun k => by unfold cartesianPhase cis; fun_prop

/-- One derivative transfer per order, with the full inverse power of the
physical observation radius retained. The remaining budget is an `L¹(dk)`
norm of the explicit normalized derivative of the symbol. -/
theorem exterior_position_le {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A)
    (hzero : (0 : Space3) ∉ tsupport A) (j : ℕ) {C R d : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hd : d ∈ detectorInterval C R) {x : Space3} (hx : x ∈ outerRegion C R) :
    ‖positionWave A d x‖ ≤ (2 * Real.pi) ^ (-3 / 2 : ℝ) *
      (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) A j k‖) / ‖x‖ ^ j := by
  obtain ⟨hx₀, hq₀, hq₁⟩ := outer_parameters hC hR hd hx
  have hq : d / ‖x‖ < 1 := hq₁.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hr := norm_pos_iff.mpr hx₀
  rw [positionWave, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_assoc]
  simp_rw [phase_normalization hx₀ d]
  rw [directional_integral_norm (direction_norm hx₀) hq₀ hq hr hA hAc hzero j]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
  simpa only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul] using
    norm_integral_le_integral_norm
      (fun k => cis (‖x‖ * normalizedPhase (direction x) (d / ‖x‖) k) *
        transportedSymbol (direction x) (d / ‖x‖) A j k)

private theorem exterior_rpow {a p : ℝ} (ha : 0 < a) (hp : p < -3) :
    IntegrableOn (fun x : Space3 => ‖x‖ ^ p) {x | a < ‖x‖} ∧
    (∫ x in {x : Space3 | a < ‖x‖}, ‖x‖ ^ p) = 4 * Real.pi * (a ^ (p + 3) / -(p + 3)) := by
  let f : ℝ → ℝ := (Ioi a).indicator (fun r => r ^ p)
  have hs : MeasurableSet {x : Space3 | a < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hi : (fun x : Space3 => f ‖x‖) = {x : Space3 | a < ‖x‖}.indicator (fun x => ‖x‖ ^ p) := rfl
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hrad (r : ℝ) : r ^ (Module.finrank ℝ Space3 - 1) • f r =
      (Ioi a).indicator (fun t : ℝ => t ^ (p + 2)) r := by
    by_cases hr : a < r
    · simp only [f, hdim, Nat.reduceSubDiff, indicator_of_mem (mem_Ioi.mpr hr), smul_eq_mul]
      rw [← Real.rpow_two, mul_comm, ← Real.rpow_add (ha.trans hr)]
    · simp [f, show r ∉ Ioi a from hr]
  have hradInt : IntegrableOn (fun r : ℝ => r ^ (p + 2)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have hsub : Ioi a ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans hx
  have hconst : (Module.finrank ℝ Space3 : ℝ) * volume.real (Metric.ball (0 : Space3) 1) =
      4 * Real.pi := by
    rw [hdim, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  constructor
  · rw [← integrable_indicator_iff hs, ← hi, integrable_fun_norm_addHaar volume]
    simp_rw [hrad]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hradInt).integrableOn
  · rw [← integral_indicator hs, ← hi, integral_fun_norm_addHaar volume]
    simp_rw [hrad]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub,
      nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hconst, integral_Ioi_rpow_of_lt (by linarith) ha,
      show p + 2 + 1 = p + 3 by ring, neg_div, ← div_neg]

/-- The squared Lebesgue exterior tail of a position wave bounded by an
inverse power of its physical radius. -/
theorem exterior_sq_le {f : Space3 → ℂ} (hf : Continuous f) {a M p : ℝ}
    (ha : 0 < a) (hp : 3 / 2 < p) (hpoint : ∀ x, a < ‖x‖ → ‖f x‖ ≤ M * ‖x‖ ^ (-p)) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) {x | a < ‖x‖} ∧
    (∫ x in {x : Space3 | a < ‖x‖}, ‖f x‖ ^ 2) ≤
      M ^ 2 * (4 * Real.pi * (a ^ (3 - 2 * p) / (2 * p - 3))) := by
  let s : Set Space3 := {x | a < ‖x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_norm
  obtain ⟨hInt, hVal⟩ := exterior_rpow (p := -(2 * p)) ha (by linarith)
  have hmajor := hInt.const_mul (M ^ 2)
  have hbound (x : Space3) (hx : x ∈ s) : ‖f x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ (-(2 * p)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hpoint x hx) 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _), show -p * (↑(2 : ℕ) : ℝ) = -(2 * p) by
      push_cast
      ring]
  have hI : IntegrableOn (fun x => ‖f x‖ ^ 2) s := by
    refine hmajor.mono' (hf.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound x hx
  refine ⟨hI, (setIntegral_mono_on hI hmajor hs hbound).trans_eq ?_⟩
  rw [integral_const_mul, hVal, show -(2 * p) + 3 = 3 - 2 * p by ring,
    show -(3 - 2 * p) = 2 * p - 3 by ring]

/-- The order-`j` normalized directional budget controls the squared outer
tail in the original spatial measure. The radial integration costs three
powers of radius, against `2*j` powers from the squared kernel. -/
theorem positionWave_outer_sq_at_order_of_rate {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (hzero : (0 : Space3) ∉ tsupport A) {j : ℕ} (hj : 2 ≤ j)
    {C R d K D rate : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hd : d ∈ detectorInterval C R)
    (hbudget : ∀ x ∈ outerRegion C R,
      (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) A j k‖) ≤ D * R ^ (K + rate * (j : ℝ))) :
    IntegrableOn (fun x => ‖positionWave A d x‖ ^ 2) (outerRegion C R) ∧
    (∫ x in outerRegion C R, ‖positionWave A d x‖ ^ 2) ≤
      (((2 * Real.pi) ^ (-3 / 2 : ℝ) * D) ^ 2 *
        (4 * Real.pi * ((C + 2) ^ (3 - 2 * (j : ℝ)) / (2 * (j : ℝ) - 3)))) *
      R ^ (2 * K + 9 - (6 - 2 * rate) * (j : ℝ)) := by
  let a := (C + 2) * R ^ 3
  let Q := (2 * Real.pi) ^ (-3 / 2 : ℝ) * D
  let e := K + rate * (j : ℝ)
  let p := 3 - 2 * (j : ℝ)
  have hr : 0 < R := zero_lt_one.trans_le hR
  have ha : 0 < a := by positivity
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hpoint (x : Space3) (hx : a < ‖x‖) : ‖positionWave A d x‖ ≤ (Q * R ^ e) * ‖x‖ ^ (-(j : ℝ)) := by
    refine (exterior_position_le hA hAc hzero j hC hR hd hx).trans ?_
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hbudget x hx) (by positivity)).trans_eq (by dsimp only [Q, e]; ring))
      (pow_nonneg (norm_nonneg _) _)
  obtain ⟨hInt, hTail⟩ := exterior_sq_le (positionWave_continuous
    (hA.continuous.integrable_of_hasCompactSupport hAc) d) ha (by linarith : 3 / 2 < (j : ℝ)) hpoint
  refine ⟨hInt, hTail.trans_eq ?_⟩
  change (Q * R ^ e) ^ 2 * (4 * Real.pi * (((C + 2) * R ^ 3) ^ p / (2 * (j : ℝ) - 3))) = _
  rw [Real.mul_rpow (by positivity : 0 ≤ C + 2) (by positivity : 0 ≤ R ^ (3 : ℕ)),
    ← Real.rpow_natCast R 3, ← Real.rpow_mul hr.le, mul_pow, ← Real.rpow_mul_natCast hr.le]
  calc
    _ = (Q ^ 2 * (4 * Real.pi * ((C + 2) ^ p / (2 * (j : ℝ) - 3)))) *
        (R ^ (e * (↑(2 : ℕ) : ℝ)) * R ^ ((↑(3 : ℕ) : ℝ) * p)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hr, show e * (↑(2 : ℕ) : ℝ) + (↑(3 : ℕ) : ℝ) * p =
        2 * K + 9 - (6 - 2 * rate) * (j : ℝ) by dsimp only [e, p]; push_cast; ring]

/-- Rapid squared Lebesgue loss on the exterior of the terminal shell, from
the installed normalized transport budgets at every fixed positive order. -/
theorem positionWave_outer_sq_rapid_of_rate (A : ℝ → Space3 → ℂ) (C K rate : ℝ) (hC : 0 ≤ C) (hrate : rate < 3)
    (hregular : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (A R) ∧ HasCompactSupport (A R) ∧
      (0 : Space3) ∉ tsupport (A R))
    (hbudget : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      ∀ x ∈ outerRegion C R,
        (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) (A R) j k‖) ≤
          D * R ^ (K + rate * (j : ℝ))) (L : ℝ) :
    ∃ M ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖positionWave (A R) d x‖ ^ 2) (outerRegion C R) ∧
      (∫ x in outerRegion C R, ‖positionWave (A R) d x‖ ^ 2) ≤ M * R ^ (-L) := by
  have hgap : 0 < 6 - 2 * rate := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (max 2 ((2 * K + 9 + L) / (6 - 2 * rate)))
  have hj₁ : (2 : ℝ) ≤ j := (le_max_left _ _).trans (le_of_lt hj)
  have hj₀ : 2 ≤ j := by exact_mod_cast hj₁
  have horder := (div_lt_iff₀ hgap).mp
    ((le_max_right 2 ((2 * K + 9 + L) / (6 - 2 * rate))).trans_lt hj)
  have hexp : 2 * K + 9 - (6 - 2 * rate) * (j : ℝ) ≤ -L := by linarith
  obtain ⟨D, hD, hB⟩ := hbudget j hj₀
  let M := ((2 * Real.pi) ^ (-3 / 2 : ℝ) * D) ^ 2 *
    (4 * Real.pi * ((C + 2) ^ (3 - 2 * (j : ℝ)) / (2 * (j : ℝ) - 3)))
  have hjDenom : 0 < 2 * (j : ℝ) - 3 := by linarith
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M, hM, fun R hR d hd => ?_⟩
  obtain ⟨hs, hcp, hz⟩ := hregular R hR
  obtain ⟨hInt, hTail⟩ := positionWave_outer_sq_at_order_of_rate hs hcp hz hj₀ hC hR hd (hB R hR d hd)
  exact ⟨hInt, hTail.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hexp) hM)⟩

/-- The order-`j` normalized directional budget controls the squared outer
tail in the original spatial measure. The radial integration costs three
powers of radius, against `2*j` powers from the squared kernel. -/
theorem positionWave_outer_sq_at_order {A : Space3 → ℂ} (hA : ContDiff ℝ ∞ A)
    (hAc : HasCompactSupport A) (hzero : (0 : Space3) ∉ tsupport A) {j : ℕ} (hj : 2 ≤ j)
    {C R d K D : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hd : d ∈ detectorInterval C R)
    (hbudget : ∀ x ∈ outerRegion C R,
      (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) A j k‖) ≤ D * R ^ (K + 3 * (j : ℝ) / 2)) :
    IntegrableOn (fun x => ‖positionWave A d x‖ ^ 2) (outerRegion C R) ∧
    (∫ x in outerRegion C R, ‖positionWave A d x‖ ^ 2) ≤
      (((2 * Real.pi) ^ (-3 / 2 : ℝ) * D) ^ 2 *
        (4 * Real.pi * ((C + 2) ^ (3 - 2 * (j : ℝ)) / (2 * (j : ℝ) - 3)))) *
      R ^ (2 * K + 9 - 3 * (j : ℝ)) := by
  have hr : K + (3 / 2 : ℝ) * (j : ℝ) = K + 3 * (j : ℝ) / 2 := by ring
  simpa only [show (6 - 2 * (3 / 2) : ℝ) = 3 by norm_num] using
    positionWave_outer_sq_at_order_of_rate (rate := 3 / 2) hA hAc hzero hj hC hR hd
      (fun x hx => hr ▸ hbudget x hx)

/-- Rapid squared Lebesgue loss on the exterior of the terminal shell, from
the installed normalized transport budgets at every fixed positive order. -/
theorem positionWave_outer_sq_rapid (A : ℝ → Space3 → ℂ) (C K : ℝ) (hC : 0 ≤ C)
    (hregular : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (A R) ∧ HasCompactSupport (A R) ∧
      (0 : Space3) ∉ tsupport (A R))
    (hbudget : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      ∀ x ∈ outerRegion C R,
        (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) (A R) j k‖) ≤
          D * R ^ (K + 3 * (j : ℝ) / 2)) (L : ℝ) :
    ∃ M ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖positionWave (A R) d x‖ ^ 2) (outerRegion C R) ∧
      (∫ x in outerRegion C R, ‖positionWave (A R) d x‖ ^ 2) ≤ M * R ^ (-L) := by
  apply positionWave_outer_sq_rapid_of_rate A C K (3 / 2) hC (by norm_num) hregular _ L
  intro j hj
  have hr : K + (3 / 2 : ℝ) * (j : ℝ) = K + 3 * (j : ℝ) / 2 := by ring
  simpa only [hr] using hbudget j hj

end QG.Scalar.Evaporation.TerminalOuterLocalization
