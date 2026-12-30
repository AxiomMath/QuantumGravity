import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Inner spatial localization for the retained terminal planes of `sp:V:det`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace
open QG.ScalarModel (Angle Space3 cis solid)
open QG.ScalarModel.BH (Wave)
open QG.ScalarModel.BH.Driven (Bplus)

namespace QG.Scalar.Evaporation.TerminalInnerLocalization

open TerminalRadialPacketTail
open TerminalRadialWindow (Taper plane)
open private kernel kernel_memLp from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialWindow

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

/-- The physical radial Fourier phase is `-h * phaseGap d x n`. -/
def phaseGap (d : ℝ) (x : Space3) (n : Angle) : ℝ := d - ⟪x, (n : Space3)⟫_ℝ

/-- The larger inner cutoff ball, with Lebesgue measure in physical position. -/
def innerBall (R : ℝ) : Set Space3 := Metric.closedBall 0 (2 * R ^ 2)

/-- The nonoscillatory radial symbol, including the real taper. The physical
factor includes any radial Jacobian or fixed physical derivative multiplier,
and `cottonInv` is the supplied inverse Cotton factor on this component. -/
def radialSymbol (T : Taper) (physical cottonInv : Angle → Wave) (n : Angle) : Wave :=
  fun h => (T.χ h : ℂ) * (physical n h * cottonInv n h)

/-- The radial half-density of the actual retained plane carries the
negative distance phase. The physical inverse phase adds `h * x·n`. -/
private theorem radialKernel_eq_representative (T : Taper) (physical cottonInv : Angle → Wave)
    (d : ℝ) (x : Space3) (n : Angle) :
    Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n) =
      ∫ h, cis ⟪h • (n : Space3), x⟫_ℝ *
        (kernel T d h * (physical n h * cottonInv n h)) := by
  rw [Bplus, ← integral_div]
  apply integral_congr_ae
  filter_upwards with h
  have hphase : cis ⟪h • (n : Space3), x⟫_ℝ * cis (-h * d) = cis (-phaseGap d x n * h) := by
    rw [real_inner_smul_left, real_inner_comm x (n : Space3)]
    rw [cis, cis, cis, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    rw [show h * ⟪x, (n : Space3)⟫_ℝ + -h * d = -phaseGap d x n * h by
      unfold phaseGap
      ring]
  rw [← hphase]
  unfold kernel radialSymbol
  ring

/-- The radial component of the spatial inverse transform on the actual plane. -/
theorem radialKernel_eq (T : Taper) (physical cottonInv : Angle → Wave)
    (d : ℝ) (x : Space3) (n : Angle) :
    Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n) =
      ∫ h, cis ⟪h • (n : Space3), x⟫_ℝ *
        (plane T d h * (physical n h * cottonInv n h)) := by
  rw [radialKernel_eq_representative]
  apply integral_congr_ae
  filter_upwards [(kernel_memLp T d).coeFn_toLp] with h hh
  rw [show plane T d h = kernel T d h from hh]

/-- The same kernel may be written with the actual `Lp` plane representative
and restricted to positive radial frequency on a positive taper band. -/
theorem radialKernel_eq_positive (T : Taper) (physical cottonInv : Angle → Wave)
    (hT : tsupport T.χ ⊆ Ioi 0) (d : ℝ) (x : Space3) (n : Angle) :
    Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n) =
      ∫ h in Ioi 0, cis ⟪h • (n : Space3), x⟫_ℝ *
        (plane T d h * (physical n h * cottonInv n h)) := by
  rw [radialKernel_eq_representative, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)]
  · apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (kernel_memLp T d).coeFn_toLp] with h hh
    rw [show plane T d h = kernel T d h from hh]
  · intro h hh
    have hz := image_eq_zero_of_notMem_tsupport (f := T.χ) (fun ht => hh (hT ht))
    simp [kernel, hz]

/-- For `R ≥ 64`, the ball of radius `2 R²` takes at most half of the
minimum terminal distance `R^(5/2)/2`, uniformly over the physical sphere. -/
theorem phaseGap_lower {R d : ℝ} (hR : 64 ≤ R) (hd : R ^ (5 / 2 : ℝ) / 2 ≤ d)
    {x : Space3} (hx : x ∈ innerBall R) (n : Angle) :
    R ^ (5 / 2 : ℝ) / 4 ≤ phaseGap d x n := by
  have hR₀ : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 64).trans hR
  have hx' : ‖x‖ ≤ 2 * R ^ 2 := by simpa [innerBall, dist_zero_right] using hx
  have hn : ‖(n : Space3)‖ = 1 := by simp
  have hinner : ⟪x, (n : Space3)⟫_ℝ ≤ ‖x‖ := by
    simpa only [hn, mul_one] using real_inner_le_norm x (n : Space3)
  have hroot : 8 ≤ Real.sqrt R := (Real.le_sqrt (by norm_num) hR₀).mpr (by norm_num; exact hR)
  have hscale : 8 * R ^ 2 ≤ R ^ (5 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hR₀
      (by norm_num) (by norm_num), Real.rpow_two, ← Real.sqrt_eq_rpow, mul_comm (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left hroot (sq_nonneg R)
  unfold phaseGap
  linarith

private theorem radialSymbol_smooth {T : Taper} {physical cottonInv : Angle → Wave} {n : Angle}
    (hT : ContDiff ℝ ∞ T.χ) (hp : ContDiff ℝ ∞ (physical n)) (hc : ContDiff ℝ ∞ (cottonInv n)) :
    ContDiff ℝ ∞ (radialSymbol T physical cottonInv n) :=
  (Complex.ofRealCLM.contDiff.comp hT).mul (hp.mul hc)

private theorem radialSymbol_compact (T : Taper) (physical cottonInv : Angle → Wave) (n : Angle) :
    HasCompactSupport (radialSymbol T physical cottonInv n) :=
  T.support.mono' fun h hh => by
    by_contra hOutside
    exact hh (by simp [radialSymbol, image_eq_zero_of_notMem_tsupport hOutside])

/-- Keeping the derivatives of the physical factor and inverse Cotton factor
explicit, the radial derivative is exactly the nested Leibniz sum. -/
theorem radialSymbol_derivative {T : Taper} {physical cottonInv : Angle → Wave} {n : Angle}
    (hT : ContDiff ℝ ∞ T.χ) (hp : ContDiff ℝ ∞ (physical n)) (hc : ContDiff ℝ ∞ (cottonInv n))
    (j : ℕ) (h : ℝ) :
    iteratedDeriv j (radialSymbol T physical cottonInv n) h =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * iteratedDeriv i (fun u => (T.χ u : ℂ)) h *
        (∑ l ∈ Finset.range (j - i + 1), ((j - i).choose l : ℂ) *
          iteratedDeriv l (physical n) h * iteratedDeriv (j - i - l) (cottonInv n) h) := by
  have hχ : ContDiff ℝ ∞ (fun u => (T.χ u : ℂ)) := Complex.ofRealCLM.contDiff.comp hT
  unfold radialSymbol
  rw [iteratedDeriv_fun_mul (hχ.of_le (by simp)).contDiffAt
    ((hp.mul hc).of_le (by simp)).contDiffAt]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_fun_mul (hp.of_le (by simp)).contDiffAt (hc.of_le (by simp)).contDiffAt]

/-- A fixed-order bound in physical units, from the full radial derivative
budget of the tapered symbol. No angular derivative is used on the inner ball. -/
theorem radial_inner_le {T : Taper} {physical cottonInv : Angle → Wave} {n : Angle}
    (hT : ContDiff ℝ ∞ T.χ) (hp : ContDiff ℝ ∞ (physical n)) (hc : ContDiff ℝ ∞ (cottonInv n))
    (j : ℕ) {R d K D : ℝ} (hR : 64 ≤ R) (hd : R ^ (5 / 2 : ℝ) / 2 ≤ d)
    {x : Space3} (hx : x ∈ innerBall R)
    (hbudget : derivativeL1 (radialSymbol T physical cottonInv n) j ≤
      D * R ^ (K + 3 * (j : ℝ) / 2)) :
    ‖Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n)‖ ≤
      ((4 : ℝ) ^ j * D / Real.sqrt (2 * Real.pi)) * R ^ (K - (j : ℝ)) := by
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 64).trans_le hR
  have hm := phaseGap_lower hR hd hx n
  have hmin : 0 < R ^ (5 / 2 : ℝ) / 4 := by positivity
  have hpos := hmin.trans_le hm
  have hweight := Bplus_weight_norm_le (radialSymbol_smooth hT hp hc)
    (radialSymbol_compact T physical cottonInv n) j (-phaseGap d x n)
  rw [abs_neg, abs_of_pos hpos] at hweight
  let e := (5 / 2 : ℝ) * (j : ℝ)
  have hpow : R ^ e / (4 : ℝ) ^ j ≤ phaseGap d x n ^ j := by
    rw [show R ^ e = (R ^ (5 / 2 : ℝ)) ^ j by
      exact Real.rpow_mul_natCast hR₀.le _ _, ← div_pow]
    exact pow_le_pow_left₀ hmin.le hm j
  have hbase : 0 < R ^ e / (4 : ℝ) ^ j := by positivity
  calc
    _ ≤ (D * R ^ (K + 3 * (j : ℝ) / 2) / Real.sqrt (2 * Real.pi)) /
        (R ^ e / (4 : ℝ) ^ j) := by
      apply (le_div_iff₀ hbase).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
        (hweight.trans (div_le_div_of_nonneg_right hbudget (Real.sqrt_nonneg _)))
    _ = ((4 : ℝ) ^ j * D / Real.sqrt (2 * Real.pi)) * (R ^ (K + 3 * (j : ℝ) / 2) / R ^ e) := by
      rw [div_div_eq_mul_div]
      ring
    _ = _ := by
      rw [← Real.rpow_sub hR₀, show K + 3 * (j : ℝ) / 2 - e = K - (j : ℝ) by
        dsimp only [e]
        ring]

/-- The angularly integrated complex inverse Fourier wave with the same
normalization as the physical three-dimensional inverse transform. -/
def positionWave (T : Taper) (physical cottonInv : Angle → Wave) (d : ℝ) (x : Space3) : ℂ :=
  (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
    ∫ n, Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n) ∂solid

theorem positionWave_eq_positive (T : Taper) (physical cottonInv : Angle → Wave)
    (hT : tsupport T.χ ⊆ Ioi 0) (d : ℝ) (x : Space3) :
    positionWave T physical cottonInv d x = (((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ n : Angle, (∫ h in Ioi (0 : ℝ), cis ⟪h • (n : Space3), x⟫_ℝ *
        (plane T d h * (physical n h * cottonInv n h))) ∂solid := by
  simp_rw [positionWave, radialKernel_eq_positive T physical cottonInv hT]

private theorem radialKernel_stronglyMeasurable {T : Taper} {physical cottonInv : Angle → Wave}
    (hp : Measurable (Function.uncurry physical)) (hc : Measurable (Function.uncurry cottonInv))
    (d : ℝ) : StronglyMeasurable (fun z : Space3 × Angle =>
      Bplus (radialSymbol T physical cottonInv z.2) (-phaseGap d z.1 z.2)) := by
  let f := fun z : (Space3 × Angle) × ℝ =>
    cis (-phaseGap d z.1.1 z.1.2 * z.2) * radialSymbol T physical cottonInv z.1.2 z.2
  have hcis : Measurable (fun z : (Space3 × Angle) × ℝ => cis (-phaseGap d z.1.1 z.1.2 * z.2)) := by
    unfold phaseGap cis
    fun_prop
  have hargs : Measurable (fun z : (Space3 × Angle) × ℝ => (z.1.2, z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have htaper : Measurable (fun z : (Space3 × Angle) × ℝ => (T.χ z.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (T.continuous.measurable.comp measurable_snd)
  have hf : StronglyMeasurable f :=
    (hcis.mul (htaper.mul ((hp.comp hargs).mul (hc.comp hargs)))).stronglyMeasurable
  simpa only [Bplus, div_eq_mul_inv] using
    (hf.integral_prod_right' (ν := (volume : Measure ℝ))).mul_const
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)

theorem positionWave_stronglyMeasurable {T : Taper} {physical cottonInv : Angle → Wave}
    (hp : Measurable (Function.uncurry physical)) (hc : Measurable (Function.uncurry cottonInv))
    (d : ℝ) : StronglyMeasurable (positionWave T physical cottonInv d) :=
  (radialKernel_stronglyMeasurable hp hc d).integral_prod_right'.const_mul _

/-- The uniform radial bound can be integrated over the actual solid angle
measure without any loss beyond its fixed total mass. -/
theorem positionWave_inner_le {T : Taper} {physical cottonInv : Angle → Wave}
    (hT : ContDiff ℝ ∞ T.χ)
    (hp : ∀ n, ContDiff ℝ ∞ (physical n)) (hc : ∀ n, ContDiff ℝ ∞ (cottonInv n))
    (hpm : Measurable (Function.uncurry physical)) (hcm : Measurable (Function.uncurry cottonInv))
    (j : ℕ) {R d K D : ℝ} (hR : 64 ≤ R) (hd : R ^ (5 / 2 : ℝ) / 2 ≤ d)
    {x : Space3} (hx : x ∈ innerBall R)
    (hbudget : ∀ n, derivativeL1 (radialSymbol T physical cottonInv n) j ≤
      D * R ^ (K + 3 * (j : ℝ) / 2)) :
    Integrable (fun n => Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n)) solid ∧
    ‖positionWave T physical cottonInv d x‖ ≤
      ((2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
        ((4 : ℝ) ^ j * D / Real.sqrt (2 * Real.pi))) * R ^ (K - (j : ℝ)) := by
  let U := ((4 : ℝ) ^ j * D / Real.sqrt (2 * Real.pi)) * R ^ (K - (j : ℝ))
  have hpoint (n : Angle) :
      ‖Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n)‖ ≤ U :=
    radial_inner_le hT (hp n) (hc n) j hR hd hx (hbudget n)
  have hm : StronglyMeasurable (fun n =>
      Bplus (radialSymbol T physical cottonInv n) (-phaseGap d x n)) :=
    (radialKernel_stronglyMeasurable (T := T) hpm hcm d).comp_measurable
      (g := fun n : Angle => (x, n)) (measurable_const.prodMk measurable_id)
  refine ⟨(integrable_const U).mono' hm.aestronglyMeasurable (.of_forall hpoint), ?_⟩
  rw [positionWave, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (integrable_const U)
    (.of_forall hpoint)) (by positivity)).trans_eq ?_
  rw [integral_const, smul_eq_mul]
  dsimp only [U]
  ring

/-- Rapid pointwise smallness on the entire larger inner cutoff ball, for
all retained distances, under the installed radial derivative budgets. -/
theorem positionWave_inner_rapid (T : ℝ → Taper) (physical cottonInv : ℝ → Angle → Wave)
    (K : ℝ)
    (hT : ∀ R, 64 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hp : ∀ R, 64 ≤ R → ∀ n, ContDiff ℝ ∞ (physical R n))
    (hc : ∀ R, 64 ≤ R → ∀ n, ContDiff ℝ ∞ (cottonInv R n))
    (hpm : ∀ R, 64 ≤ R → Measurable (Function.uncurry (physical R)))
    (hcm : ∀ R, 64 ≤ R → Measurable (Function.uncurry (cottonInv R)))
    (hbudget : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ n,
      derivativeL1 (radialSymbol (T R) (physical R) (cottonInv R) n) j ≤
        D * R ^ (K + 3 * (j : ℝ) / 2)) (L : ℝ) :
    ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d, R ^ (5 / 2 : ℝ) / 2 ≤ d →
      ∀ x ∈ innerBall R, ‖positionWave (T R) (physical R) (cottonInv R) d x‖ ≤ M * R ^ (-L) := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max 0 (K + L))
  have hj₀ : 0 < j := by exact_mod_cast (le_max_left _ _).trans_lt hj
  have hexp : K - (j : ℝ) ≤ -L := by linarith [(le_max_right 0 (K + L)).trans_lt hj]
  obtain ⟨D, hD, hB⟩ := hbudget j hj₀
  let M := (2 * Real.pi) ^ (-3 / 2 : ℝ) * solid.real univ *
    ((4 : ℝ) ^ j * D / Real.sqrt (2 * Real.pi))
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M, hM, fun R hR d hd x hx => ?_⟩
  exact (positionWave_inner_le (hT R hR) (hp R hR) (hc R hR) (hpm R hR) (hcm R hR)
    j hR hd hx (hB R hR)).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1 : ℝ) ≤ 64).trans hR) hexp) hM)

/-- The actual three-dimensional volume cost of the inner cutoff. -/
theorem innerBall_volume_real (R : ℝ) :
    (volume : Measure Space3).real (innerBall R) = (32 * Real.pi / 3) * R ^ (6 : ℝ) := by
  rw [Measure.real, innerBall, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), show R ^ (6 : ℝ) = R ^ (6 : ℕ) by simp]
  ring

/-- A pointwise estimate on the physical ball gives its squared Lebesgue
`L²` loss, with the exact volume factor. -/
theorem innerBall_sq_le {E : Type*} [NormedAddCommGroup E] {f : Space3 → E}
    (hf : StronglyMeasurable f) {R M : ℝ} (hbound : ∀ x ∈ innerBall R, ‖f x‖ ≤ M) :
    IntegrableOn (fun x => ‖f x‖ ^ 2) (innerBall R) ∧
    (∫ x in innerBall R, ‖f x‖ ^ 2) ≤ M ^ 2 * ((32 * Real.pi / 3) * R ^ (6 : ℝ)) := by
  have hs : MeasurableSet (innerBall R) := measurableSet_closedBall
  have hfinite : (volume : Measure Space3) (innerBall R) < ⊤ :=
    (isCompact_closedBall (0 : Space3) (2 * R ^ 2)).measure_lt_top
  have hmajor : IntegrableOn (fun _ : Space3 => M ^ 2) (innerBall R) :=
    integrableOn_const hfinite.ne
  have hpoint (x : Space3) (hx : x ∈ innerBall R) : ‖f x‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2
  have hi : IntegrableOn (fun x => ‖f x‖ ^ 2) (innerBall R) := by
    refine hmajor.mono' (hf.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x hx
  refine ⟨hi, (setIntegral_mono_on hi hmajor hs hpoint).trans_eq ?_⟩
  rw [setIntegral_const, smul_eq_mul, innerBall_volume_real, mul_comm]

/-- The angularly integrated retained wave loses rapidly small squared
Lebesgue `L²` mass when the larger inner cutoff ball is removed. -/
theorem positionWave_inner_sq_rapid (T : ℝ → Taper) (physical cottonInv : ℝ → Angle → Wave)
    (K : ℝ)
    (hT : ∀ R, 64 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hp : ∀ R, 64 ≤ R → ∀ n, ContDiff ℝ ∞ (physical R n))
    (hc : ∀ R, 64 ≤ R → ∀ n, ContDiff ℝ ∞ (cottonInv R n))
    (hpm : ∀ R, 64 ≤ R → Measurable (Function.uncurry (physical R)))
    (hcm : ∀ R, 64 ≤ R → Measurable (Function.uncurry (cottonInv R)))
    (hbudget : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ n,
      derivativeL1 (radialSymbol (T R) (physical R) (cottonInv R) n) j ≤
        D * R ^ (K + 3 * (j : ℝ) / 2)) (L : ℝ) :
    ∃ A ≥ 0, ∀ R, 64 ≤ R → ∀ d, R ^ (5 / 2 : ℝ) / 2 ≤ d →
      IntegrableOn (fun x => ‖positionWave (T R) (physical R) (cottonInv R) d x‖ ^ 2) (innerBall R) ∧
      (∫ x in innerBall R, ‖positionWave (T R) (physical R) (cottonInv R) d x‖ ^ 2) ≤ A * R ^ (-L) := by
  let k := (L + 6) / 2
  obtain ⟨M, _, hM⟩ := positionWave_inner_rapid T physical cottonInv K hT hp hc hpm hcm hbudget k
  refine ⟨M ^ 2 * (32 * Real.pi / 3), by positivity, fun R hR d hd => ?_⟩
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 64).trans_le hR
  obtain ⟨hInt, hTail⟩ := innerBall_sq_le (positionWave_stronglyMeasurable (T := T R)
    (hpm R hR) (hcm R hR) d) (hM R hR d hd)
  refine ⟨hInt, hTail.trans_eq ?_⟩
  calc
    _ = (M ^ 2 * (32 * Real.pi / 3)) * ((R ^ (-k)) ^ 2 * R ^ (6 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hR₀.le, ← Real.rpow_add hR₀,
        show -k * (↑(2 : ℕ) : ℝ) + 6 = -L by push_cast; dsimp only [k]; ring]

end QG.Scalar.Evaporation.TerminalInnerLocalization
