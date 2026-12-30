import QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall
import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative overlap of the native radial datum with its untapered chart. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule units r active)
open QG.Canonical.BH (native)
open Dirichlet (x_sub)
open private cutoff_lipschitz polar_sphere_L2 sphericalMean
  from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private amplitude_translated scalar_L2_triangle
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private native_dilation_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
open private reference_dilation_valid reference_dilation_pos scalar_componentLp_continuous
  from QG.Scalar.Geometry.Radial.Mesh.RadialStageActualProbe
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private continuation_native_dilation_fourier translate_zero_amp
  from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {s : Schedule} {j : ℕ}

/-- At a fixed band, every Fourier norm of the tapered spherical
difference is bounded by the scalar L² difference of the inputs in
their respective native centres. -/
theorem stage_radialData_bound_centred (S : Stage s j) (m : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ k : Space3, ‖bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)‖ ≤ M)
    (z w : Amp) (hz : Amplitude z) (hw : Amplitude w) :
      let u := DS.translate (-centre S.probe S.cutoff z) z
      let v := DS.translate (-centre S.probe S.cutoff w) w
      xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w)) ≤
        M * lpNorm (fun k => u k sc - v k sc) 2 volume := by
  let A (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  have hc : Continuous S.taper := by
    have h : Continuous (fun x => (1 : ℝ) - (1 - S.taper x)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hAc : Continuous A := (Real.continuous_sqrt.comp
    (continuous_const.add (continuous_norm.pow 2))).pow m |>.mul
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).mul (hc.comp continuous_norm))
  have hAL : MemLp A ∞ volume := memLp_top_of_bound hAc.aestronglyMeasurable M (.of_forall hA)
  let R (q : Amp) := DS.translate (-centre S.probe S.cutoff q) q
  let F (q : Amp) (k : Space3) := A k • R q k sc
  have hF (q : Amp) (hq : Amplitude q) : MemLp (F q) 2 volume :=
    hAL.smul ((amplitude_translated hq _).1 sc)
  have hn (k : Space3) (n : Angle) : ‖‖k‖ • (n : Space3)‖ = ‖k‖ := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
  have he (q : Amp) (k : Space3) : xWeight m (toEnergy units (S.radialData q)) k sc =
      sphericalMean (F q) k := by
    change bracket k ^ m • (Real.sqrt (units.hbar * ‖k‖) •
      ((∫ n : Angle, S.taper ‖‖k‖ • (n : Space3)‖ • R q (‖k‖ • (n : Space3)) sc ∂solid) /
        (4 * Real.pi : ℝ))) = _
    simp only [sphericalMean, F, A, bracket, hn, mul_smul, integral_smul]
    simp [Complex.real_smul, div_eq_mul_inv, mul_assoc]
  let Y := xWeight m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w))
  have hY : Amplitude Y := x_sub (stage_radialData_smoothEnergy S hz m)
    (stage_radialData_smoothEnergy S hw m)
  have hs : scalar Y = Y := by
    funext k c
    rcases c with c | ⟨⟩
    · change (0 : ℂ) = bracket k ^ m •
        (Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ) - Real.sqrt (units.hbar * ‖k‖) • (0 : ℂ))
      simp
    · rfl
  change normAmp Y ≤ _
  rw [← hs, normAmp_scalar_eq_lpNorm hY]
  have hEq : (fun k => Y k sc) =ᵐ[volume] sphericalMean (F z - F w) := by
    filter_upwards [(polar_sphere_L2 (hF z hz)).1, (polar_sphere_L2 (hF w hw)).1] with k hzi hwi
    have hL : Y k sc = xWeight m (toEnergy units (S.radialData z)) k sc -
      xWeight m (toEnergy units (S.radialData w)) k sc := by
      simp only [Y, xWeight, weightedAmp, Pi.smul_apply, Pi.sub_apply, smul_sub]
    rw [hL, he, he, sphericalMean, sphericalMean, sphericalMean, ← sub_div]
    simp only [Pi.sub_apply, integral_sub hzi hwi]
  have hLpEq : lpNorm (fun k => Y k sc) 2 volume =
      lpNorm (sphericalMean (F z - F w)) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae hEq)
  rw [hLpEq]
  refine (polar_sphere_L2 ((hF z hz).sub (hF w hw))).2.trans ?_
  let D (k : Space3) := R z k sc - R w k sc
  have hD : MemLp D 2 volume := ((amplitude_translated hz _).1 sc).sub ((amplitude_translated hw _).1 sc)
  refine (lpNorm_mono_real (hD.norm.const_mul M) (fun k => ?_)).trans_eq ?_
  · change ‖A k • R z k sc - A k • R w k sc‖ ≤ M * ‖D k‖
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)
  · change lpNorm (M • fun k => ‖D k‖) 2 volume = M * lpNorm D 2 volume
    rw [lpNorm_const_smul, lpNorm_norm hD.aestronglyMeasurable]
    simp [Real.nnnorm_of_nonneg hM]

private theorem taper_interval (S : Stage s j) (r : ℝ) : 0 ≤ S.taper r ∧ S.taper r ≤ 1 := by
  have hmon := S.taperStep.2.2.1
  have hl := hmon (min_le_right (s.band j / 2) r)
  have hh := hmon (le_max_right (s.band j) r)
  rw [S.taperStep.2.2.2.1 _ (min_le_left _ _)] at hl
  rw [S.taperStep.2.2.2.2 _ (le_max_left _ _)] at hh
  exact ⟨by linarith, by linarith⟩

/-- The stage multiplier norm grows by at most band to the power m+1,
with a constant independent of the supplied taper and mesh. -/
theorem stage_radialData_power_bound (S : Stage s j) (m : ℕ) (hb : 1 ≤ s.band j)
    (z w : Amp) (hz : Amplitude z) (hw : Amplitude w) :
    let u := DS.translate (-centre S.probe S.cutoff z) z
    let v := DS.translate (-centre S.probe S.cutoff w) w
    xNorm m (toEnergy units (S.radialData z) - toEnergy units (S.radialData w)) ≤
      (2^m * Real.sqrt units.hbar * s.band j ^ (m+1)) *
        lpNorm (fun k => u k sc - v k sc) 2 volume := by
  let b := s.band j
  have hb' : 0 ≤ b := by dsimp [b]; linarith
  apply stage_radialData_bound_centred S m (by positivity) _ z w hz hw
  intro k
  have hT := taper_interval S ‖k‖
  have hBr : 0 ≤ bracket k := Real.sqrt_nonneg _
  have hA := mul_nonneg (pow_nonneg hBr m)
    (mul_nonneg (Real.sqrt_nonneg (units.hbar * ‖k‖)) hT.1)
  rw [Real.norm_eq_abs, abs_of_nonneg hA]
  by_cases hk : ‖k‖ ≤ b
  · have hbr : bracket k ≤ 2 * b := by
      unfold bracket
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity, by
        have hbb := mul_le_mul (show (1 : ℝ) ≤ b from hb) hb (by norm_num) hb'
        have hkk := pow_le_pow_left₀ (norm_nonneg k) hk 2
        nlinarith only [hbb, hkk]⟩
    have hsq : Real.sqrt ‖k‖ ≤ b := by
      apply (Real.sqrt_le_iff).2
      have hbb := mul_le_mul (show (1 : ℝ) ≤ b from hb) hb (by norm_num) hb'
      exact ⟨hb', by nlinarith only [hk, hbb]⟩
    rw [Real.sqrt_mul units.quantum.le]
    calc
      _ ≤ (2 * b)^m * (Real.sqrt units.hbar * b * 1) := by
        apply mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbr _)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) hT.2 hT.1
            (mul_nonneg (Real.sqrt_nonneg _) hb')
        · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hT.1
        · positivity
      _ = _ := by dsimp only [b]; rw [mul_pow, pow_succ]; ring
  · have ht : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ (le_of_not_ge hk)]
    rw [ht, mul_zero, mul_zero]
    positivity

private theorem scalar_translation_first_moment {w : Amp} (hw : Amplitude w)
    (hw₁ : X 1 (toEnergy units (scalar w))) (a : Space3) :
    lpNorm (fun k => DS.translate a w k sc - w k sc) 2 volume ≤
      ‖a‖ * (lpNorm (fun k => w k sc) 2 volume + xNorm 1 (toEnergy units (scalar w))) := by
  let v := xWeight 1 (toEnergy units (scalar w))
  let f (k : Space3) := ‖w k sc‖
  let g (k : Space3) := ‖v k sc‖
  have hf : MemLp f 2 volume := (hw.1 sc).norm
  have hg : MemLp g 2 volume := (hw₁.1 sc).norm
  have hG : lpNorm g 2 volume = xNorm 1 (toEnergy units (scalar w)) := by
    have hvs : scalar v = v := by
      funext k c
      cases c
      · simp [v, scalar, xWeight, toEnergy, weightedAmp]
      · rfl
    change lpNorm g 2 volume = normAmp v
    rw [← hvs, normAmp_scalar_eq_lpNorm hw₁, lpNorm_norm (hw₁.1 sc).aestronglyMeasurable]
  have hscalar (k : Space3) : ‖k‖ * f k ≤ f k + g k := by
    have h : ‖k‖ ≤ 1 + bracket k * Real.sqrt ‖k‖ := by
      by_cases hk : ‖k‖ ≤ 1
      · exact hk.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      · have h₁ : 1 ≤ Real.sqrt ‖k‖ := by simpa using Real.sqrt_le_sqrt (le_of_not_ge hk)
        have h₂ : ‖k‖ ≤ bracket k := by
          exact (Real.le_sqrt (norm_nonneg k) (by positivity)).mpr (by linarith)
        exact (le_mul_of_one_le_right (norm_nonneg k) h₁).trans
          ((mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
    have heg : g k = (bracket k * Real.sqrt ‖k‖) * f k := by
      change ‖bracket k ^ (1 : ℕ) • (Real.sqrt (units.hbar * ‖k‖) • w k sc)‖ = _
      rw [pow_one, norm_smul, norm_smul, Real.norm_of_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), show units.hbar = 1 from rfl, one_mul, mul_assoc]
    rw [heg, ← one_add_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hpt (k : Space3) : ‖DS.translate a w k sc - w k sc‖ ≤ ‖a‖ * (f k + g k) := by
    change ‖cis (-⟪k, a⟫_ℝ) * w k sc - w k sc‖ ≤ _
    rw [← sub_one_mul, norm_mul]
    have hp : ‖cis (-⟪k, a⟫_ℝ) - 1‖ ≤ ‖k‖ * ‖a‖ := by
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
        (by simpa only [norm_neg, Real.norm_eq_abs] using abs_real_inner_le_norm k a)
    calc
      _ ≤ (‖k‖ * ‖a‖) * f k := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = ‖a‖ * (‖k‖ * f k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hscalar k) (norm_nonneg _)
  calc
    _ ≤ lpNorm (‖a‖ • (f + g)) 2 volume :=
      lpNorm_mono_real ((hf.add hg).const_smul ‖a‖) hpt
    _ ≤ _ := by
      rw [lpNorm_const_smul, Real.nnnorm_of_nonneg (norm_nonneg a), ← hG,
        ← lpNorm_norm (hw.1 sc).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_left (lpNorm_add_le hf (by norm_num)) (norm_nonneg _)

private theorem centre_le_of_uniform_margins (S : Stage s j) {w z : Amp}
    (hw : Amplitude w) (hz : Amplitude z) (hr : radialScalar w)
    {B R lower : ℝ} (hB : lpNorm (fun k => w k sc) 2 volume ≤ B)
    (hD : lpNorm (fun k => z k sc - w k sc) 2 volume ≤ 1)
    (hl : 0 < lower)
    (hsw : Function.support (weight S.probe S.cutoff w) ⊆ closedBall (0 : Space3) R)
    (hsz : Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) R)
    (hmw : Integrable (fun y => weight S.probe S.cutoff w y • y))
    (hmz : Integrable (fun y => weight S.probe S.cutoff z y • y))
    (hnw : lower ≤ normalization S.probe S.cutoff w)
    (hnz : lower ≤ normalization S.probe S.cutoff z)
    {L : ℝ≥0} (hL : LipschitzWith L S.cutoff) :
    let C := ∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2
    let K := (L : ℝ) * (2 * B + 1) * C * R *
      (volume : Measure Space3).real (closedBall (0 : Space3) R) / lower
    ‖centre S.probe S.cutoff z‖ ≤ K * lpNorm (fun k => z k sc - w k sc) 2 volume := by
  intro C K
  let D := lpNorm (fun k => z k sc - w k sc) 2 volume
  let W (q : Amp) := weight S.probe S.cutoff q
  let F (y : Space3) := (W z y - W w y) • y
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans hB
  have hMw : (∫ y, W w y • y) = 0 := by
    have h := S.centre_zero hr
    change -(normalization S.probe S.cutoff w)⁻¹ • (∫ y, W w y • y) = 0 at h
    exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (inv_ne_zero (hl.trans_le hnw).ne'))
  have hF : (∫ y, F y) = ∫ y, W z y • y := by
    simp only [F, sub_smul]
    rw [integral_sub hmz hmw, hMw, sub_zero]
  have hSupp (y : Space3) (hy : y ∉ closedBall (0 : Space3) R) : F y = 0 := by
    have h₁ : W z y = 0 := by_contra fun hn => hy (hsz hn)
    have h₂ : W w y = 0 := by_contra fun hn => hy (hsw hn)
    simp [F, h₁, h₂]
  let C₀ := (L : ℝ) * (2 * B + 1) * C * R
  have hFbd (y : Space3) (hy : y ∈ closedBall (0 : Space3) R) : ‖F y‖ ≤ C₀ * D := by
    have h := hL.dist_le_mul (probePower S.probe (DS.translate y z))
      (probePower S.probe (DS.translate y w))
    rw [dist_eq_norm, Real.dist_eq] at h
    have hPower : ‖W z y - W w y‖ ≤ (L : ℝ) * (D * (2 * B + 1) * C) := by
      refine h.trans (mul_le_mul_of_nonneg_left ((stage_probePower_sub_bound S hz hw y).trans ?_)
        L.coe_nonneg)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num)) hD)
          lpNorm_nonneg) hC
    rw [show ‖F y‖ = ‖W z y - W w y‖ * ‖y‖ from norm_smul _ _]
    have hyR : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy
    calc
      _ ≤ ((L : ℝ) * (D * (2 * B + 1) * C)) * R :=
        mul_le_mul hPower hyR (norm_nonneg _) ((norm_nonneg _).trans hPower)
      _ = C₀ * D := by dsimp only [C₀]; ring
  have hM : ‖∫ y, W z y • y‖ ≤
      C₀ * D * (volume : Measure Space3).real (closedBall (0 : Space3) R) := by
    rw [← hF, ← setIntegral_eq_integral_of_forall_compl_eq_zero hSupp]
    exact norm_setIntegral_le_of_norm_le_const_ae measure_closedBall_lt_top
      ((ae_restrict_mem measurableSet_closedBall).mono hFbd)
  have hNz := hl.trans_le hnz
  change ‖-(normalization S.probe S.cutoff z)⁻¹ • (∫ y, W z y • y)‖ ≤ K * D
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hNz)]
  calc
    _ ≤ lower⁻¹ * (C₀ * D * (volume : Measure Space3).real (closedBall (0 : Space3) R)) :=
      mul_le_mul ((inv_le_inv₀ hNz hl).mpr hnz) hM (norm_nonneg _) (inv_nonneg.mpr hl.le)
    _ = K * D := by dsimp only [K, C₀]; ring

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- For a fixed continuation date, chart budget and installed probes, the
same explicit inverse-band power gives overlap on every sufficiently late
stage, uniformly over native dilations and arbitrary physical placements. -/
theorem continuation_native_chart_overlap_inverse_power
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {s : Schedule}
    (S : ∀ j, Stage s j) (m : ℕ) {d : ℝ} (hd : 0 < d) {n : ℕ}
    (p : Fin n → Amp) {e : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i))
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * e ≤ probePower p (L • dilate L (toAmp units (A.y t)))) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
    ∃ c > (0 : ℝ), ∀ᶠ j in atTop, ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ (z : Amp) (a : Space3),
      Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc)
        2 volume < c / s.band j ^ (m + 1) →
      let q := toEnergy units ((T j).radialData z)
      SmoothEnergy q ∧
        xNorm m (q - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) < d := by
  classical
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨w, hw, _, hrad, _, hAE⟩ := continuation_scalar_fourier_representative A t
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  let F (L : I) : Amp := (L : ℝ) • dilate L (toAmp units (A.y t))
  let E (l : ℕ) := 2 * 4 ^ l * xNorm l (A.y t)
  have hE₀ (l : ℕ) : 0 ≤ E l := by dsimp [E, xNorm, normAmp]; positivity
  have hf (L : I) : Amplitude (f L) := reference_dilation_valid hw L
  have hr (L : I) : radialScalar (f L) := by
    intro k l hkl
    have h := hrad ((L : ℝ) • k) ((L : ℝ) • l) (by rw [norm_smul, norm_smul, hkl])
    simp only [f, dilate, Pi.smul_apply, h]
  have hEq (L : I) : (fun k => f L k sc) =ᵐ[volume] (fun k => F L k sc) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (reference_dilation_pos L).ne').ae hAE] with k hk
    change w ((L : ℝ) • k) sc = toAmp units (A.y t) ((L : ℝ) • k) sc at hk
    simp only [f, F, dilate, Pi.smul_apply, hk]
  have hEnergy (L : I) : toEnergy units (scalar (f L)) =ᵐ[volume] toEnergy units (scalar (F L)) := by
    filter_upwards [hEq L] with k hk
    have h : scalar (f L) k = scalar (F L) k := by
      funext i
      cases i <;> simp [scalar, hk]
    simp only [toEnergy, weightedAmp, h]
  have hFourier (L : I) (l : ℕ) : X l (toEnergy units (scalar (f L))) ∧
      xNorm l (toEnergy units (scalar (f L))) ≤ E l := by
    have h := continuation_native_dilation_fourier A t L 0
    exact ⟨(amplitude_congr (xWeight_congr (hEnergy L))).mpr (h.1 l),
      (xNorm_eq_of_ae l (hEnergy L)).le.trans (h.2 l)⟩
  have hc := scalar_componentLp_continuous (F := f) hf (native_dilation_continuous hw)
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ : IsCompact (univ : Set I)).exists_bound_of_continuousOn hc.continuousOn
  let B := max B₀ 0
  have hB (L : I) : lpNorm (fun k => f L k sc) 2 volume ≤ B := by
    have h := hB₀ L (mem_univ L)
    rw [Lp.norm_toLp] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨D₀, hD₀, lower, hlower, R, hR, hMargin⟩ := continuation_stage_probe_margins A t (T 0) 0 hpower
  obtain ⟨L₀, hL₀⟩ := cutoff_lipschitz (T 0)
  let C := ∑ i, (lpNorm (fun k => p i k sc) 2 volume)^2
  let K := (L₀ : ℝ) * (2 * B + 1) * C * R *
    (volume : Measure Space3).real (closedBall (0 : Space3) R) / lower
  have hK : 0 ≤ K := by
    have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    dsimp only [K, B]
    positivity
  let K₁ := (2 : ℝ)^m * Real.sqrt units.hbar * (1 + K * (B + E 1))
  have hK₁ : 0 ≤ K₁ := by
    have h := hE₀ 1
    dsimp only [K₁, B]
    positivity
  let c := min (min D₀ 1) (d / (2 * (K₁ + 1)))
  have hc₀ : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc₀, ?_⟩
  have hBandTop := (s.slow s.band (by simp)).1
  filter_upwards [hBandTop.eventually_ge_atTop 1, hBandTop.eventually_ge_atTop (4 * E (m + 1) / d)]
    with j hb hLarge L hL z a hz hNear
  let u : I := ⟨L, hL⟩
  let z₀ := DS.translate (-a) z
  let D := lpNorm (fun k => z₀ k sc - f u k sc) 2 volume
  let q (v : Amp) := toEnergy units ((T j).radialData v)
  let y := toEnergy units (scalar (F u))
  let y₀ := toEnergy units (scalar (f u))
  have hb₀ := zero_lt_one.trans_le hb
  have hpow : 1 ≤ s.band j ^ (m + 1) := one_le_pow₀ hb
  have hWidth : c / s.band j ^ (m + 1) ≤ c := div_le_self hc₀.le hpow
  have hz₀ : Amplitude z₀ := amplitude_translated hz (-a)
  have hdf : (fun k => z k sc - DS.translate a (f u) k sc) =ᵐ[volume]
      (fun k => z k sc - DS.translate a (F u) k sc) := by
    filter_upwards [hEq u] with k hk
    simp only [DS.translate, Pi.smul_apply, hk]
  have hD : D < c / s.band j ^ (m + 1) := by
    have h := scalar_L2_distance_translate hz (amplitude_translated (hf u) a) (-a)
    rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp] at h
    exact (h.trans (congrArg ENNReal.toReal (eLpNorm_congr_ae hdf))).trans_lt hNear
  have hD₀' : c ≤ D₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hD₁ : D ≤ 1 := (hD.le.trans hWidth).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hClose (v : Amp) : lpNorm (fun k => v k sc - f u k sc) 2 volume < D₀ →
      ∃ L ∈ Icc (1 / 4 : ℝ) 4, ∃ a ∈ closedBall (0 : Space3) 0,
        lpNorm (fun k => v k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc)
          2 volume < D₀ := by
    intro hv
    refine ⟨L, hL, 0, mem_closedBall_self le_rfl, ?_⟩
    rw [translate_zero_amp]
    have hi := (EventuallyEq.rfl (f := fun k => v k sc)).sub (hEq u)
    exact (congrArg ENNReal.toReal (eLpNorm_congr_ae hi)).symm.trans_lt hv
  obtain ⟨hs₀, hi₀, hm₀, hn₀⟩ := hMargin z₀ hz₀ (hClose z₀ (hD.trans_le (hWidth.trans hD₀')))
  obtain ⟨hsf, _, hmf, hnf⟩ := hMargin (f u) (hf u) (hClose (f u) (by simpa using hD₀))
  have hCentre : ‖centre (T j).probe (T j).cutoff z₀‖ ≤ K * D :=
    centre_le_of_uniform_margins (T 0) (hf u) hz₀ (hr u) (hB u) hD₁ hlower
      hsf hs₀ hmf hm₀ hnf hn₀ hL₀
  let a₀ := -centre (T j).probe (T j).cutoff z₀
  have hPhase := scalar_translation_first_moment (hf u) (hFourier u 1).1 a₀
  have hShift : lpNorm (fun k => DS.translate a₀ (f u) k sc - f u k sc) 2 volume ≤
      K * D * (B + E 1) := by
    refine hPhase.trans (mul_le_mul ?_ (add_le_add (hB u) (hFourier u 1).2) (add_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg hK lpNorm_nonneg))
    dsimp only [a₀]
    rw [norm_neg]
    exact hCentre
  have hPert : xNorm m (q z₀ - q (f u)) ≤ K₁ * (s.band j ^ (m + 1) * D) := by
    have hF := stage_radialData_power_bound (T j) m hb z₀ (f u) hz₀ (hf u)
    simp only [(T j).centre_zero (hr u), neg_zero, translate_zero_amp] at hF
    have hDist := scalar_L2_triangle (amplitude_translated hz₀ a₀)
      (amplitude_translated (hf u) a₀) (hf u)
    rw [scalar_L2_distance_translate hz₀ (hf u)] at hDist
    refine hF.trans ((mul_le_mul_of_nonneg_left (hDist.trans (add_le_add le_rfl hShift)) (by positivity)).trans_eq ?_)
    dsimp only [K₁]
    ring
  have hSmall : K₁ * (s.band j ^ (m + 1) * D) < d / 2 := by
    have hDc : s.band j ^ (m + 1) * D < c :=
      (lt_div_iff₀' (pow_pos hb₀ _)).mp hD
    have hcd : c ≤ d / (2 * (K₁ + 1)) := min_le_right _ _
    have hcd' := (le_div_iff₀ (by positivity : 0 < 2 * (K₁ + 1))).mp hcd
    nlinarith only [hcd', hc₀, mul_le_mul_of_nonneg_left hDc.le hK₁]
  obtain ⟨hTX, hT⟩ := stage_radialData_xNorm_error (T j) (hr u) (hFourier u (m + 1)).1
  have hT' : xNorm m (q (f u) - y₀) ≤ d / 2 := by
    refine hT.trans ((mul_le_mul_of_nonneg_left (hFourier u (m + 1)).2 (by positivity)).trans ?_)
    have hLarge' := (div_le_iff₀ hd).mp hLarge
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hb₀).mpr
    nlinarith only [hLarge']
  have hre : (T j).radialData z = (T j).radialData z₀ := by
    have hzEq : DS.translate a z₀ = z := by
      dsimp only [z₀]
      rw [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, translate_zero_amp]
    rw [← hzEq]
    exact stage_radialData_translate (T j) z₀ a hi₀ hm₀ (hlower.trans_le hn₀).ne'
  refine ⟨stage_radialData_smoothEnergy (T j) hz, ?_⟩
  change xNorm m (q z - y) < d
  have hqy : q z₀ - y₀ =ᵐ[volume] q z₀ - y := (EventuallyEq.rfl (f := q z₀)).sub (hEnergy u)
  rw [show q z = q z₀ from congrArg (toEnergy units) hre, ← xNorm_eq_of_ae m hqy,
    show q z₀ - y₀ = (q z₀ - q (f u)) + (q (f u) - y₀) by abel]
  exact (xNorm_add_le (x_sub (stage_radialData_smoothEnergy (T j) hz₀ m)
    (stage_radialData_smoothEnergy (T j) (hf u) m)) hTX).trans_lt
    ((add_lt_add_of_lt_of_le (hPert.trans_lt hSmall) hT').trans_eq (add_halves d))

/-- With localized Parseval and the stated polynomial moment estimate, the
unchanged physical mesh spends at most half the chart width on each active
reference. Projecting any half-width perturbation puts its actual stage
datum in the same order-`m` chart. -/
theorem continuation_native_mesh_inside_quantified_chart
    (A : QG.Canonical.BH.Continuation g J) (t : ℝ) {s : Schedule}
    (S : ∀ j, Stage s j) (m : ℕ) {d : ℝ} (hd : 0 < d)
    (radius : ℕ → ℝ → ℝ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {order growth : ℕ}
    (hPower : (m + 2) + growth ≤ 32 * order)
    (hMoments : ∀ᶠ j in atTop, ∀ R, active R j →
      ∀ a ∈ closedBall (0 : Space3) (radius j R),
        ∃ M : ScalarLogAngularMesh (S j) (DS.translate a (native R j (A.y t))) order,
          M.momentNorm ≤ C₁ * s.band j ^ growth) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e : ℝ, ∃ he : 0 < e,
    ∃ hp : ∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i),
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
    ∃ c > (0 : ℝ), ∀ᶠ R in atTop, ∀ j, active R j →
      ∀ a ∈ closedBall (0 : Space3) (radius j R),
        let w := DS.translate a (native R j (A.y t))
        let ρ := c / s.band j ^ (m + 1)
        lpNorm (fun k => (T j).project w k sc - w k sc) 2 volume ≤ ρ / 2 ∧
        ∀ z : Amp, Amplitude z →
          lpNorm (fun k => z k sc - w k sc) 2 volume < ρ / 2 →
          let q := toEnergy units ((T j).radialData ((T j).project z))
          SmoothEnergy q ∧ xNorm m (q - toEnergy units (scalar (native R j (A.y t)))) < d := by
  obtain ⟨n, p, e, he, hp, hPowerRef⟩ := continuation_select_native_probes A t
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) p he hp
  obtain ⟨c, hc, hChart⟩ := continuation_native_chart_overlap_inverse_power A t S m hd p he hp hPowerRef
  let width (j : ℕ) (_ : ℝ) := c / s.band j ^ (m + 1)
  have hMesh := continuation_active_native_stage_moment_moving_halfWidth A t S radius width
    hc hC₁ (p := m + 2) (q := m + 1) (by omega) hPower
    (.of_forall fun _ _ _ => le_rfl) hMoments
  have hChartActive := eventually_active_stage_of_eventually (p := fun j R =>
    ∀ z : Amp, ∀ a : Space3, Amplitude z →
      lpNorm (fun k => z k sc - DS.translate a (native R j (A.y t)) k sc) 2 volume < width j R →
      let q := toEnergy units ((T j).radialData z)
      SmoothEnergy q ∧ xNorm m (q - toEnergy units (scalar (native R j (A.y t)))) < d)
    (hChart.mono fun j h R hR => h (R / r j) (active_ratio R j hR))
  refine ⟨n, p, e, he, hp, c, hc, ?_⟩
  filter_upwards [hMesh, hChartActive] with R hM hC j hR a ha
  let w := DS.translate a (native R j (A.y t))
  have hw : Amplitude w := amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hmw : lpNorm (fun k => (T j).project w k sc - w k sc) 2 volume ≤ width j R / 2 :=
    hM j hR a ha
  refine ⟨hmw, fun z hz hNear => ?_⟩
  have hz' := stage_project_amplitude (T j) z
  have hw' := stage_project_amplitude (T j) w
  have hDist := scalar_L2_triangle hz' hw' hw
  have hContract := stage_project_scalar_contract (T j) hz hw
  have hNear' := hDist.trans_lt
    ((add_lt_add_of_lt_of_le (hContract.trans_lt hNear) hmw).trans_eq (add_halves (width j R)))
  exact hC j hR ((T j).project z) a hz' hNear'

end QG.Scalar.Geometry
