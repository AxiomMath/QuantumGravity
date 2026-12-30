import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinLineIntensity
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives

/-! The late one-leg intensity of the smoothly indexed temporal rows,
using the literal opening taper and the original physical Lebesgue line. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic
open scoped ContDiff Topology

namespace QG.Scalar.Evaporation.ClockJoinIndexedTimeTail

open ClockJoinLineIntensity TerminalRadialPacketTail
open private Bplus_continuous iteratedDeriv_integrable tail_on_right
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
open private iteratedDeriv_ofReal_local from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTaperDerivatives
open private openingFrequency_plateau from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles

/-- The frequency envelope after the original opening taper, with the
common free phase and the relative temporal index removed. -/
def taperedEnvelope (s : IdleLaw.Setting) (f : Wave) : Wave :=
  fun k => (openingFrequency s k : ℂ) * f k

/-- The tapered physical time row, with only the indexed delay restored. -/
def indexedTimeRow (s : IdleLaw.Setting) (f : Wave) (center : ℝ) : Wave :=
  fun t => Bplus (taperedEnvelope s f) (t - center)

private theorem openingFrequency_complex_smooth (s : IdleLaw.Setting) :
    ContDiff ℝ ∞ (fun k => (openingFrequency s k : ℂ)) :=
  contDiff_infty.2 (openingFrequency_taper s).1.1

private theorem taperedEnvelope_smooth_compact (s : IdleLaw.Setting) {f : Wave}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (taperedEnvelope s f) ∧ HasCompactSupport (taperedEnvelope s f) := by
  refine ⟨(openingFrequency_complex_smooth s).mul hf, ?_⟩
  apply (openingFrequency_taper s).1.2.1.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro k hk
  simp only [Function.mem_support, ne_eq, taperedEnvelope] at hk ⊢
  exact fun h => hk (by rw [h, zero_mul])

/-- The inverse date in the smooth opening effect cancels the common
free-flight phase. The remaining shift is the relative temporal delay. -/
theorem indexedTimeRow_eq_lineDate (s : IdleLaw.Setting) {f : Wave}
    (u : LineL2) (hu : (u : Wave) =ᵐ[volume] f) (b center t : ℝ) :
    Bplus (fun k => (openingFrequency s k : ℂ) *
      lineDate (-b) (lineDate (b + center) u) k) t = indexedTimeRow s f center t := by
  rw [Bplus_lineDate_neg]
  have hShift := Bplus_lineDate_neg (openingFrequency s) (-(b + center)) (t + b) u
  rw [neg_neg, show t + b + -(b + center) = t - center by ring] at hShift
  rw [hShift, indexedTimeRow]
  unfold Bplus
  congr 1
  apply integral_congr_ae
  filter_upwards [hu] with k hk
  change cis ((t - center) * k) * ((openingFrequency s k : ℂ) * u k) =
    cis ((t - center) * k) * ((openingFrequency s k : ℂ) * f k)
  rw [hk]

/-- In the smooth-port convention the frequency offset in the indexed
phase contributes a scalar of modulus one. The delay is the period
times the index, with the positive index advancing the distance. -/
theorem Bplus_opening_centeredPhase (s : IdleLaw.Setting) (f : Wave) (T frequency t : ℝ) (k : ℤ) :
    Bplus (fun h => (openingFrequency s h : ℂ) *
      (cis (-((k : ℝ) * T) * (h - frequency)) * f h)) t =
      cis ((k : ℝ) * T * frequency) * indexedTimeRow s f ((k : ℝ) * T) t := by
  let center := (k : ℝ) * T
  have hPhase (h : ℝ) : cis (-center * (h - frequency)) = cis (center * frequency) * cis (-center * h) := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change Bplus (fun h => (openingFrequency s h : ℂ) *
    (cis (-center * (h - frequency)) * f h)) t = cis (center * frequency) * indexedTimeRow s f center t
  calc
    _ = cis (center * frequency) * Bplus (fun h => cis (-center * h) * taperedEnvelope s f h) t := by
      unfold Bplus
      rw [← mul_div_assoc, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with h
      rw [hPhase]
      unfold taperedEnvelope
      ring
    _ = _ := by rw [Bplus_modulated, indexedTimeRow]

/-- The literal stationary port has the same phase-stripped zero-index
profile in every slot of one frequency band. -/
theorem Bplus_opening_meshPort {s : IdleLaw.Setting} (d : Mesh s) (j : ℕ) (k : ℤ) (t : ℝ) :
    Bplus (taperedEnvelope s (IdleLaw.port d j k)) t =
      cis ((k : ℝ) * period d * mass s j) *
        indexedTimeRow s (IdleLaw.port d j 0) ((k : ℝ) * period d) t := by
  have hPort (h : ℝ) : IdleLaw.port d j k h =
      cis (-((k : ℝ) * period d) * (h - mass s j)) * IdleLaw.port d j 0 h := by
    simp [IdleLaw.port, cis, mul_comm, neg_mul]
  unfold taperedEnvelope
  simp_rw [hPort]
  exact Bplus_opening_centeredPhase s (IdleLaw.port d j 0) (period d) (mass s j) t k

/-- Exact derivative cost of multiplying the phase-stripped row by the
opening taper. The row budgets use frequency Lebesgue L¹ norms. -/
theorem taperedEnvelope_derivativeL1_le (s : IdleLaw.Setting) {f : Wave}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) (U : ℕ → ℝ)
    (hU : ∀ i ≤ n, ∀ k, |iteratedDeriv i (openingFrequency s) k| ≤ U i) :
    derivativeL1 (taperedEnvelope s f) n ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U i * derivativeL1 f (n - i) := by
  let g : Wave := fun k => (openingFrequency s k : ℂ)
  have hg : ContDiff ℝ ∞ g := openingFrequency_complex_smooth s
  have hgReal : ContDiff ℝ ∞ (openingFrequency s) :=
    contDiff_infty.2 (openingFrequency_plateau s).1
  have hfinite (i : ℕ) :
      Integrable (fun k => ((n.choose i : ℝ) * U i) * ‖iteratedDeriv (n - i) f k‖) :=
    (iteratedDeriv_integrable hf hc (n - i)).norm.const_mul _
  have hPoint (k : ℝ) :
      ‖iteratedDeriv n (taperedEnvelope s f) k‖ ≤
        ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * U i) * ‖iteratedDeriv (n - i) f k‖ := by
    change ‖iteratedDeriv n (g * f) k‖ ≤ _
    rw [iteratedDeriv_mul (hg.of_le (by simp)).contDiffAt (hf.of_le (by simp)).contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hTaper : ‖iteratedDeriv i g k‖ ≤ U i := by
      dsimp [g]
      rw [iteratedDeriv_ofReal_local hgReal.contDiffAt, Complex.norm_real]
      exact hU i (Finset.mem_range_succ_iff.mp hi) k
    rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc, ← mul_assoc (n.choose i : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTaper (Nat.cast_nonneg _)) (norm_nonneg _)
  obtain ⟨hs, hcompact⟩ := taperedEnvelope_smooth_compact s hf
  unfold derivativeL1
  calc
    _ ≤ ∫ k, ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * U i) *
        ‖iteratedDeriv (n - i) f k‖ :=
      integral_mono (iteratedDeriv_integrable hs hcompact n).norm
        (integrable_finsetSum _ fun i _ => hfinite i) hPoint
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => hfinite i]
      simp_rw [integral_const_mul]

/-- A delay ceiling separated from the threshold by a positive margin
gives the squared one-row tail at any positive integration-by-parts order. -/
theorem indexedTimeRow_tail_sq_le (s : IdleLaw.Setting) {f : Wave} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (hn : 0 < n) {a center margin : ℝ} (hm : 0 < margin)
    (hcenter : center + margin ≤ a) :
    IntegrableOn (fun t => ‖indexedTimeRow s f center t‖ ^ 2) (Ioi a) ∧
    (∫ t in Ioi a, ‖indexedTimeRow s f center t‖ ^ 2) ≤
      (derivativeL1 (taperedEnvelope s f) n / Real.sqrt (2 * Real.pi)) ^ 2 *
        (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  obtain ⟨hs, hc⟩ := taperedEnvelope_smooth_compact s hf
  have hB := (Bplus_continuous (hs.continuous.integrable_of_hasCompactSupport hc)).norm
  have hDist : margin ≤ a - center := by linarith only [hcenter]
  obtain ⟨hInt, hTail⟩ := tail_on_right hB (fun _ => norm_nonneg _) hn
    (Bplus_weight_norm_le hs hc n) (hm.trans_le hDist) (by norm_num : |(1 : ℝ)| = 1)
  simp only [one_mul] at hInt hTail
  let w : ℝ → ℝ := fun t => ‖Bplus (taperedEnvelope s f) t‖ ^ 2
  have hPre : (fun t : ℝ => t - center) ⁻¹' Ioi (a - center) = Ioi a := by
    ext t
    simp
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) center
  have hEmb := (Homeomorph.subRight center).measurableEmbedding
  have hi := (hmp.integrableOn_comp_preimage hEmb).2 hInt
  have hEq := hmp.setIntegral_preimage_emb hEmb w (Ioi (a - center))
  change IntegrableOn (fun t => ‖indexedTimeRow s f center t‖ ^ 2)
    ((fun t : ℝ => t - center) ⁻¹' Ioi (a - center)) at hi
  change (∫ t in (fun t : ℝ => t - center) ⁻¹' Ioi (a - center),
    ‖indexedTimeRow s f center t‖ ^ 2) = ∫ t in Ioi (a - center), w t at hEq
  rw [hPre] at hi hEq
  refine ⟨hi, hEq.le.trans (hTail.trans ?_)⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_nonpos hm hDist (by linarith : 1 - 2 * (n : ℝ) ≤ 0)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by linarith)) (sq_nonneg _)

/-- A literal stationary mesh port pays only the derivative cost of
its tapered zero-index profile, independently of its temporal index. -/
theorem meshPort_tail_sq_le {s : IdleLaw.Setting} (d : Mesh s)
    (hspacing : 0 < spacing s) {j : ℕ} (hj : 0 < j) (k : ℤ)
    {n : ℕ} (hn : 0 < n) {a margin : ℝ} (hm : 0 < margin)
    (hcenter : (k : ℝ) * period d + margin ≤ a) :
    IntegrableOn (fun t => ‖Bplus (taperedEnvelope s (IdleLaw.port d j k)) t‖ ^ 2) (Ioi a) ∧
    (∫ t in Ioi a, ‖Bplus (taperedEnvelope s (IdleLaw.port d j k)) t‖ ^ 2) ≤
      (derivativeL1 (taperedEnvelope s (IdleLaw.port d j 0)) n / Real.sqrt (2 * Real.pi)) ^ 2 *
        (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  have hf : ContDiff ℝ ∞ (IdleLaw.port d j 0) :=
    contDiff_infty.2 (visitPort_positiveBand d hspacing hj 0).1
  simp_rw [Bplus_opening_meshPort, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact indexedTimeRow_tail_sq_le s hf hn hm hcenter

/-- The finite synthesis pays the sum of the individual squared tail
budgets times the squared coefficient norm, with arbitrary complex
coefficients and without an orthogonality assumption on the tails. -/
theorem indexedTimeRows_tail_sq_le {ι : Type*} (I : Finset ι) (s : IdleLaw.Setting)
    (f : ι → Wave) (center : ι → ℝ) (coeff : ι → ℂ)
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) {a : ℝ} (B : ι → ℝ)
    (hB : ∀ i ∈ I, IntegrableOn (fun t => ‖indexedTimeRow s (f i) (center i) t‖ ^ 2) (Ioi a) ∧
      (∫ t in Ioi a, ‖indexedTimeRow s (f i) (center i) t‖ ^ 2) ≤ B i) :
    IntegrableOn (fun t => ‖∑ i ∈ I, coeff i • indexedTimeRow s (f i) (center i) t‖ ^ 2) (Ioi a) ∧
    (∫ t in Ioi a, ‖∑ i ∈ I, coeff i • indexedTimeRow s (f i) (center i) t‖ ^ 2) ≤
      (∑ i ∈ I, B i) * ∑ i ∈ I, ‖coeff i‖ ^ 2 := by
  let D : ℝ := ∑ i ∈ I, ‖coeff i‖ ^ 2
  let W (i : ι) (t : ℝ) : ℂ := indexedTimeRow s (f i) (center i) t
  have hPoint (t : ℝ) : ‖∑ i ∈ I, coeff i • W i t‖ ^ 2 ≤ D * ∑ i ∈ I, ‖W i t‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖coeff i‖) (fun i => ‖W i t‖))
    simpa only [norm_smul] using norm_sum_le I (fun i => coeff i • W i t)
  have hMajor : IntegrableOn (fun t => D * ∑ i ∈ I, ‖W i t‖ ^ 2) (Ioi a) :=
    (integrable_finsetSum I fun i hi => (hB i hi).1).const_mul _
  have hcont : Continuous (fun t => ‖∑ i ∈ I, coeff i • W i t‖ ^ 2) := by
    apply (continuous_finsetSum I fun i hi => ?_).norm.pow
    obtain ⟨hs, hc⟩ := taperedEnvelope_smooth_compact s (hf i hi)
    have hshift : Continuous (fun t : ℝ => t - center i) :=
      continuous_id.sub continuous_const
    have hcoeff : Continuous (fun _ : ℝ => coeff i) := continuous_const
    exact hcoeff.smul ((Bplus_continuous
      (hs.continuous.integrable_of_hasCompactSupport hc)).comp hshift)
  have hInt : IntegrableOn (fun t => ‖∑ i ∈ I, coeff i • W i t‖ ^ 2) (Ioi a) := by
    apply hMajor.mono' hcont.aestronglyMeasurable
    exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint t
  refine ⟨hInt, (integral_mono hInt hMajor hPoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i hi => (hB i hi).1), mul_comm D]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i hi => (hB i hi).2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)


/-- The literal taper costs at most the same derivative power as an
envelope whose derivatives grow at a rate at least linear in R.
The small fixed epsilon is uniform over settings and frequencies. -/
theorem taperedEnvelope_derivativeL1_rate_eventually (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ {f : Wave}, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ {K α : ℝ}, 1 ≤ α → ∀ D : ℕ → ℝ, (∀ i, 0 ≤ D i) →
          (∀ i ≤ n, derivativeL1 f i ≤ D i * r j ^ (K + α * (i : ℝ))) →
          derivativeL1 (taperedEnvelope s f) n ≤
            (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D (n - i)) *
              r j ^ (K + α * (n : ℝ) + ε) := by
  have hχ : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n + 1), ∀ s : IdleLaw.Setting, s.1 = j →
      ∀ k, |iteratedDeriv i (openingFrequency s) k| ≤ r j ^ ((i : ℝ) + ε) :=
    (eventually_all_finset _).mpr fun i _ => openingFrequency_deriv_eventually i hε
  filter_upwards [hχ] with j hj s hs f hf hc K α hα D hD hBudget
  have hR : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hR' : 0 < r j := zero_lt_one.trans_le hR
  refine (taperedEnvelope_derivativeL1_le s hf hc n (fun i => r j ^ ((i : ℝ) + ε))
    (fun i hi k => hj i (Finset.mem_range_succ_iff.mpr hi) s hs k)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hin := Finset.mem_range_succ_iff.mp hi
  have hExp : (i : ℝ) + ε + (K + α * ((n - i : ℕ) : ℝ)) ≤ K + α * (n : ℝ) + ε := by
    rw [Nat.cast_sub hin]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hα) (Nat.cast_nonneg (α := ℝ) i)]
  calc
    _ ≤ ((n.choose i : ℝ) * r j ^ ((i : ℝ) + ε)) *
        (D (n - i) * r j ^ (K + α * ((n - i : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (hBudget _ (Nat.sub_le _ _)) (by positivity)
    _ = ((n.choose i : ℝ) * D (n - i)) *
        r j ^ ((i : ℝ) + ε + (K + α * ((n - i : ℕ) : ℝ))) := by
      rw [Real.rpow_add hR' ((i : ℝ) + ε) (K + α * ((n - i : ℕ) : ℝ))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hExp)
      (mul_nonneg (Nat.cast_nonneg _) (hD _))

/-- For the retained low indices (including one slot of live mismatch),
a period below R^(5/4) puts the translated center below half the
R^(3/2) comparison threshold on all sufficiently late dyads. -/
theorem indexedCenter_le_eventually :
    ∀ᶠ j in atTop, ∀ (T : ℝ), 0 ≤ T → T ≤ r j ^ (5 / 4 : ℝ) →
      ∀ k : ℤ, (k : ℝ) ≤ 3 * r j ^ (1 / 8 : ℝ) + 1 →
        (k : ℝ) * T ≤ r j ^ (3 / 2 : ℝ) / 2 := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hR).eventually_ge_atTop 8]
    with j hj T hT hTu k hk
  change 8 ≤ r j ^ (1 / 8 : ℝ) at hj
  have hr : 0 < r j := by unfold r; positivity
  calc
    _ ≤ (3 * r j ^ (1 / 8 : ℝ) + 1) * T := mul_le_mul_of_nonneg_right hk hT
    _ ≤ (4 * r j ^ (1 / 8 : ℝ)) * r j ^ (5 / 4 : ℝ) :=
      mul_le_mul (by linarith only [hj]) hTu hT (by positivity)
    _ = 4 * r j ^ (11 / 8 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hr, show (1 / 8 + 5 / 4 : ℝ) = 11 / 8 by norm_num]
    _ ≤ (r j ^ (1 / 8 : ℝ) / 2) * r j ^ (11 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hj]) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hr, show (1 / 8 + 11 / 8 : ℝ) = 3 / 2 by norm_num]

/-- The original mesh period is within the budget of the indexed
center estimate uniformly over the admissible mesh and grid price. -/
theorem meshPeriod_le_eventually :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j →
      (2 / 5 : ℝ) * r j ≤ s.2.1 → s.2.1 ≤ 3 * r j →
      ∀ d : Mesh s, 0 ≤ period d ∧ period d ≤ r j ^ (5 / 4 : ℝ) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hLog := hR.eventually ((isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (show (0 : ℝ) < 1 / 24 by norm_num))
  filter_upwards [hR.eventually_ge_atTop 3, hLog] with j hR₃ hLog' s _ hLower hUpper d
  let R := r j
  let price := s.2.1
  have hR' : 0 < R := by dsimp [R]; linarith
  have hPrice : 1 ≤ price := by dsimp [R, price] at *; linarith only [hLower, hR₃]
  have hε := d.allowed.2.2.2.2.2.1
  have hMul : 1 + d.ε ≤ 2 := by linarith only [hε.2]
  have hPriceSq : price ≤ R ^ 2 := hUpper.trans
    (by dsimp [R]; nlinarith only [mul_nonneg (sub_nonneg.mpr hR₃) hR'.le])
  have hLogPrice : Real.log price ≤ 2 * Real.log R := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (zero_lt_one.trans_le hPrice) hPriceSq
  have hLogSq : Real.log R ^ 2 ≤ (1 / 24) * R ^ (1 / 4 : ℝ) := by
    change ‖Real.log R ^ (2 : ℝ)‖ ≤ (1 / 24 : ℝ) * ‖R ^ (1 / 4 : ℝ)‖ at hLog'
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log R)),
      Real.norm_of_nonneg (Real.rpow_nonneg hR'.le _)] using hLog'
  have hPeriod₀ : 0 ≤ period d := by
    unfold period length₂
    exact mul_nonneg (mul_nonneg (by linarith only [hε.1]) (zero_le_one.trans hPrice)) (sq_nonneg _)
  refine ⟨hPeriod₀, ?_⟩
  change (1 + d.ε) * price * Real.log price ^ 2 ≤ R ^ (5 / 4 : ℝ)
  calc
    _ ≤ 2 * (3 * R) * (2 * Real.log R) ^ 2 :=
      mul_le_mul
        (mul_le_mul hMul hUpper (zero_le_one.trans hPrice) (by norm_num))
        (pow_le_pow_left₀ (Real.log_nonneg hPrice) hLogPrice 2) (sq_nonneg _) (by positivity)
    _ = R * (24 * Real.log R ^ 2) := by ring
    _ ≤ R * R ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hLogSq]) hR'.le
    _ = _ := by
      nth_rw 1 [← Real.rpow_one R]
      rw [← Real.rpow_add hR', show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num]

/-- The actual threshold has room for the comparison tail and any
fixed linear date, packing, or directionwise phase allowance. -/
theorem openingThreshold_room_eventually (K : ℝ) :
    ∀ᶠ j in atTop, r j ^ (3 / 2 : ℝ) + K * r j ≤ r j ^ (9 / 4 : ℝ) := by
  have hR : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hR).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hR).eventually_ge_atTop (2 * K)]
    with j h₁ h₂
  change 2 ≤ r j ^ (3 / 4 : ℝ) at h₁
  change 2 * K ≤ r j ^ (5 / 4 : ℝ) at h₂
  have hr : 0 < r j := by unfold r; positivity
  have hFirst := mul_le_mul_of_nonneg_right h₁
    (Real.rpow_nonneg hr.le (3 / 2 : ℝ))
  rw [← Real.rpow_add hr, show (3 / 4 + 3 / 2 : ℝ) = 9 / 4 by norm_num] at hFirst
  have hSecond := mul_le_mul_of_nonneg_right h₂ hr.le
  nth_rw 3 [← Real.rpow_one (r j)] at hSecond
  rw [← Real.rpow_add hr, show (5 / 4 + 1 : ℝ) = 9 / 4 by norm_num] at hSecond
  linarith only [hFirst, hSecond]

/-- At order n the fixed half-margin yields the explicit rate
R^(2 K + 3/2 - (3 - 2 α)n) on the original time line. -/
theorem indexedTimeRow_tail_sq_rate (s : IdleLaw.Setting) {f : Wave} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (hn : 0 < n) {a center K α B : ℝ}
    (ha : r s.1 ^ (3 / 2 : ℝ) ≤ a) (hcenter : center ≤ r s.1 ^ (3 / 2 : ℝ) / 2)
    (hbudget : derivativeL1 (taperedEnvelope s f) n ≤ B * r s.1 ^ (K + α * (n : ℝ))) :
    IntegrableOn (fun t => ‖indexedTimeRow s f center t‖ ^ 2) (Ioi a) ∧
    (∫ t in Ioi a, ‖indexedTimeRow s f center t‖ ^ 2) ≤
      ((B / Real.sqrt (2 * Real.pi)) ^ 2 /
        ((2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 2 * (n : ℝ)))) *
          r s.1 ^ (2 * K + 3 / 2 - (3 - 2 * α) * (n : ℝ)) := by
  let R := r s.1
  let q := 1 - 2 * (n : ℝ)
  let d := 2 * (n : ℝ) - 1
  let e := K + α * (n : ℝ)
  have hR : 0 < R := by dsimp [R]; unfold r; positivity
  have hMargin : 0 < R ^ (3 / 2 : ℝ) / 2 := by positivity
  have hd : 0 < d := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  obtain ⟨hInt, hTail⟩ := indexedTimeRow_tail_sq_le s hf hn hMargin
    (show center + R ^ (3 / 2 : ℝ) / 2 ≤ a by linarith only [ha, hcenter])
  refine ⟨hInt, hTail.trans ?_⟩
  have hscaled :
      (derivativeL1 (taperedEnvelope s f) n / Real.sqrt (2 * Real.pi)) ^ 2 ≤
        (B / Real.sqrt (2 * Real.pi)) ^ 2 * R ^ (e * 2) := by
    calc
      _ ≤ (B * R ^ e / Real.sqrt (2 * Real.pi)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (derivativeL1_nonneg _ _) (Real.sqrt_nonneg _))
          (div_le_div_of_nonneg_right hbudget (Real.sqrt_nonneg _)) 2
      _ = _ := by
        rw [show B * R ^ e / Real.sqrt (2 * Real.pi) =
          (B / Real.sqrt (2 * Real.pi)) * R ^ e by ring, mul_pow,
          ← Real.rpow_natCast (R ^ e) 2, ← Real.rpow_mul hR.le]
        rfl
  change (derivativeL1 (taperedEnvelope s f) n / Real.sqrt (2 * Real.pi)) ^ 2 *
        ((R ^ (3 / 2 : ℝ) / 2) ^ q / d) ≤ _
  have hmpow : (R ^ (3 / 2 : ℝ) / 2) ^ q = R ^ ((3 / 2 : ℝ) * q) / (2 : ℝ) ^ q := by
    rw [Real.div_rpow (Real.rpow_nonneg hR.le _) (by norm_num) q, ← Real.rpow_mul hR.le]
  calc
    _ ≤ ((B / Real.sqrt (2 * Real.pi)) ^ 2 * R ^ (e * 2)) *
        ((R ^ (3 / 2 : ℝ) / 2) ^ q / d) :=
      mul_le_mul_of_nonneg_right hscaled (div_nonneg (Real.rpow_nonneg hMargin.le _) hd.le)
    _ = ((B / Real.sqrt (2 * Real.pi)) ^ 2 / (d * (2 : ℝ) ^ q)) *
        (R ^ (e * 2) * R ^ ((3 / 2 : ℝ) * q)) := by
      rw [hmpow]
      ring
    _ = _ := by
      rw [← Real.rpow_add hR, show e * 2 + (3 / 2 : ℝ) * q =
        2 * K + 3 / 2 - (3 - 2 * α) * (n : ℝ) by dsimp only [e, q]; ring]

/-- Rapid squared tails for a polynomial list of smooth live or low
emitted rows. The order and constant may depend on the requested power,
the common derivative budgets and the common polynomial size bound.
The estimate is uniform over the labelled rows and all coefficients. -/
theorem indexedTimeRows_tail_sq_rapid {ι θ : Type*}
    (setting : θ → IdleLaw.Setting) (I : θ → Finset ι) (f : θ → ι → Wave)
    (center : θ → ι → ℝ) (a : θ → ℝ)
    (hf : ∀ z i, i ∈ I z → ContDiff ℝ ∞ (f z i))
    (hmargin : ∀ᶠ j in atTop, ∀ z, (setting z).1 = j →
      r j ^ (3 / 2 : ℝ) ≤ a z ∧ ∀ i ∈ I z, center z i ≤ r j ^ (3 / 2 : ℝ) / 2)
    {K α P C : ℝ} (hα : α < 3 / 2)
    (hcard : ∀ᶠ j in atTop, ∀ z, (setting z).1 = j → ((I z).card : ℝ) ≤ C * r j ^ P)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ᶠ j in atTop, ∀ z, (setting z).1 = j →
      ∀ i ∈ I z, derivativeL1 (taperedEnvelope (setting z) (f z i)) n ≤
        B * r j ^ (K + α * (n : ℝ)))
    (L : ℝ) :
    ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ z, (setting z).1 = j → ∀ coeff : ι → ℂ,
      IntegrableOn
        (fun t => ‖∑ i ∈ I z, coeff i • indexedTimeRow (setting z) (f z i) (center z i) t‖ ^ 2)
        (Ioi (a z)) ∧
      (∫ t in Ioi (a z), ‖∑ i ∈ I z, coeff i •
        indexedTimeRow (setting z) (f z i) (center z i) t‖ ^ 2) ≤
        A * r j ^ (-L) * ∑ i ∈ I z, ‖coeff i‖ ^ 2 := by
  have hgap : 0 < 3 - 2 * α := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((2 * K + 3 / 2 + P + L) / (3 - 2 * α)))
  have hn₀ : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have horder := (div_lt_iff₀ hgap).mp
    ((le_max_right 0 ((2 * K + 3 / 2 + P + L) / (3 - 2 * α))).trans_lt hn)
  let E := 2 * K + 3 / 2 - (3 - 2 * α) * (n : ℝ)
  have hExp : P + E ≤ -L := by dsimp [E]; linarith
  obtain ⟨B, _, hB⟩ := hbudget n hn₀
  let A := (B / Real.sqrt (2 * Real.pi)) ^ 2 /
    ((2 * (n : ℝ) - 1) * (2 : ℝ) ^ (1 - 2 * (n : ℝ)))
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max C 0 * A, mul_nonneg (le_max_right _ _) hA, ?_⟩
  filter_upwards [hmargin, hcard, hB] with j hM hC hB' z hz coeff
  have hR : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hR' := zero_lt_one.trans_le hR
  have hrow (i : ι) (hi : i ∈ I z) := indexedTimeRow_tail_sq_rate (setting z) (hf z i hi) hn₀
    (a := a z) (center := center z i) (K := K) (α := α) (B := B)
    (by rw [hz]; exact (hM z hz).1) (by rw [hz]; exact (hM z hz).2 i hi)
    (by rw [hz]; exact hB' z hz i hi)
  obtain ⟨hInt, hTail⟩ := indexedTimeRows_tail_sq_le (I z) (setting z) (f z) (center z)
    coeff (hf z) (fun _ => A * r j ^ E) fun i hi => by
      obtain ⟨hiInt, hiTail⟩ := hrow i hi
      exact ⟨hiInt, by rw [hz] at hiTail; exact hiTail⟩
  refine ⟨hInt, hTail.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (max C 0 * r j ^ P) * (A * r j ^ E) :=
      mul_le_mul_of_nonneg_right ((hC z hz).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg hR'.le _))) (by positivity)
    _ = max C 0 * A * r j ^ (P + E) := by rw [Real.rpow_add hR']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hExp)
      (mul_nonneg (le_max_right _ _) hA)

end QG.Scalar.Evaporation.ClockJoinIndexedTimeTail
