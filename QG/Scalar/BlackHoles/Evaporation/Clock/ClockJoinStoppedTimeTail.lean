import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinIndexedTimeTail
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOldFlightMargin
import QG.Canonical.BlackHoles.OldPrompt

/-! The old stopped-train early tail on the physical Lebesgue time line.
The reached transmitted kernel and prompt enter through their own
comparison to the coherently synthesized rows. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.BH.Driven
open QG.Scalar.Microscopic
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinStoppedTimeTail

open ClockJoinIndexedTimeTail ClockJoinOldFlightMargin ClockJoinOpticalModulation TerminalRadialPacketTail
open private length_pos from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle
open private taperedEnvelope_smooth_compact from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinIndexedTimeTail
open private Bplus_continuous tail_on_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail

/-- The stopped crossing interval, including the two spare ends. -/
def stoppedCrossingWindow (s : IdleLaw.Setting) : Set ℝ :=
  Icc (-r s.1) (last (tag s) + r s.1)

/-- The actual old flight distance before the common free phase. -/
def stoppedCenter (s : IdleLaw.Setting) (v : ℝ) : ℝ :=
  opens s - M (tag s) * v

/-- The tapered time profile of one stopped crossing row. -/
def stoppedTimeRow (s : IdleLaw.Setting) (f : Wave) (v : ℝ) : Wave :=
  indexedTimeRow s f (stoppedCenter s v)

/-- In the physical join phase, the stopped crossing phase subtracts
the crossing distance from the frozen date and keeps the spatial phase. -/
theorem atJoin_stopped_phase (c : Constants) (R : ℝ) (s : IdleLaw.Setting) (l : Tag)
    (hAge : QG.Canonical.OldPrompt.joinAge R l = opens s) (v : ℝ)
    (a : Amp) (k : Space3) (j : Component) :
    QG.Canonical.OldPrompt.atJoin c R l
      (fun p e => cis (M (tag s) * v * frequency c p) * a p e) k j =
      cis (-(⟪centre l, c.length • k⟫_ℝ + stoppedCenter s v * frequency c k)) * a k j := by
  rw [QG.Canonical.OldPrompt.atJoin_phase, hAge, ← mul_assoc]
  congr 1
  simp only [cis, ← Complex.exp_add, stoppedCenter]
  congr 1
  push_cast
  ring

/-- For the actual travelling prompt, the remaining input is a
stopped-crossing description of the transmitted arm before the installed
join phase. The description retains the original prompt and its weight. -/
theorem travelling_prompt_stopped_phase {c : Constants} {x : Realized c}
    {field : QG.ScalarModel.Field x} {J : ℝ} {F : Barrier} {f : Factors x}
    {B : QG.Canonical.BH.System field f J F} (I : QG.Canonical.BH.Inputs B)
    {R : ℝ} (hR : 0 < R) {q : QG.ScalarModel.BH.Front.Fine}
    (hl : QG.Canonical.BH.valid B.clock.s q.1)
    (hu : QG.Canonical.ReleasedColumn.workingAge q.1 (QG.Canonical.OldPrompt.joinAge R q.1))
    (s : IdleLaw.Setting) (hAge : QG.Canonical.OldPrompt.joinAge R q.1 = opens s)
    (v : ℝ) (a : Amp)
    (hOptical :
      let l := q.1
      let flight := (I.released.row R hR l hl q.2.2).flight
      let pulse := (Real.sqrt (M l * total l * prompt l)) • QG.Canonical.BH.Front.pulse I.profile l q.2.2
      QG.Canonical.ReleasedColumn.armMode (c := c) B.H monopole l
        (QG.Canonical.ReleasedColumn.promptWaves (I.released.optical l hl) flight.travelBand
          (QG.Canonical.OldPrompt.joinAge R l) pulse) 0 =
        fun p e => cis (M (tag s) * v * frequency c p) * a p e)
    (k : Space3) (j : Component) :
    QG.Canonical.OldPrompt.travelling I R hR q hl k j =
      cis (-(⟪centre q.1, c.length • k⟫_ℝ + stoppedCenter s v * frequency c k)) * a k j := by
  rw [QG.Canonical.OldPrompt.travelling_on I R hR hl hu]
  dsimp only at hOptical ⊢
  rw [hOptical]
  exact atJoin_stopped_phase c R s q.1 hAge v a k j

/-- The inverse date strips the common free phase in the old row just as
in the live row. The stopped crossing center survives exactly. -/
theorem stoppedTimeRow_eq_lineDate (s : IdleLaw.Setting) {f : Wave}
    (u : LineL2) (hu : (u : Wave) =ᵐ[volume] f) (b v t : ℝ) :
    Bplus (fun k => (openingFrequency s k : ℂ) *
      lineDate (-b) (lineDate (b + stoppedCenter s v) u) k) t = stoppedTimeRow s f v t :=
  indexedTimeRow_eq_lineDate s u hu b (stoppedCenter s v) t

/-- The stopped crossing centers leave a fixed positive fraction of
R^(5/2) above the literal opening threshold and any fixed linear allowance. -/
theorem stoppedCenter_gap_eventually {κ : ℝ} (hκ : 0 < κ) (K : ℝ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → κ * r j ≤ M (tag s) →
      ∀ a ≤ r j ^ (9 / 4 : ℝ) + K * r j, ∀ v ∈ stoppedCrossingWindow s,
        a + (κ / 4) * r j ^ (5 / 2 : ℝ) ≤ stoppedCenter s v := by
  filter_upwards [oldFlightFloor_eventually hκ K,
    oldFlightFloor_eventually (show 0 < κ / 2 by linarith) K]
    with j hFull hHalf s hs hMass a ha v hv
  have hR : 0 < r j := by unfold r; positivity
  have hMass' := (mul_le_mul_of_nonneg_right (by linarith only [hκ] : κ / 2 ≤ κ) hR.le).trans hMass
  have hFloor := (hFull s hs hMass).2
  have hCut := (hHalf s hs hMass').1
  have hCenter := oldFlightFloor_le_distance s ((mul_pos hκ hR).le.trans hMass) hv.2
  change a + (κ / 4) * r j ^ (5 / 2 : ℝ) ≤ opens s - M (tag s) * v
  linarith only [ha, hCut, hFloor, hCenter]

/-- The same positive margin survives the allowed date, packing delay,
and free or spatial modulation at every original angular fibre. -/
theorem stoppedCenter_directionwise_gap_eventually (c : Constants) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, ∀ s : IdleLaw.Setting, s.1 = j → κ * r j ≤ M (tag s) →
      ∀ (b δ d : ℝ) (X : Space3), |b| ≤ r j → |δ| ≤ r j →
        |d| ≤ r j → ‖X‖ ≤ r j → ∀ direction : Angle, ∀ v ∈ stoppedCrossingWindow s,
          r j ^ (9 / 4 : ℝ) + (b + δ) - opticalShift c.length d X direction +
            (κ / 4) * r j ^ (5 / 2 : ℝ) ≤ stoppedCenter s v := by
  filter_upwards [stoppedCenter_gap_eventually hκ (2 + 2 / c.length)]
    with j hj s hs hM b δ d X hb hδ hd hX direction v hv
  have hPhase : |opticalShift c.length d X direction| ≤ (2 / c.length) * r j := by
    refine (opticalShift_abs_le (length_pos c) d X direction).trans ?_
    rw [show (2 / c.length) * r j = (r j + r j) / c.length by ring]
    exact div_le_div_of_nonneg_right (add_le_add hd hX) (length_pos c).le
  apply hj s hs hM _ _ v hv
  rw [add_mul, two_mul]
  linarith only [(le_abs_self b).trans hb, (le_abs_self δ).trans hδ,
    (neg_le_abs (opticalShift c.length d X direction)).trans hPhase]

/-- The quantitative reflected one-row tail on the closed early
half-line. The derivative norm is on the phase-stripped tapered spectrum. -/
theorem stoppedTimeRow_early_sq_le (s : IdleLaw.Setting) {f : Wave} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (hn : 0 < n) {a v margin : ℝ} (hm : 0 < margin)
    (hcenter : a + margin ≤ stoppedCenter s v) :
    IntegrableOn (fun t => ‖stoppedTimeRow s f v t‖ ^ 2) (Iic a) ∧
    (∫ t in Iic a, ‖stoppedTimeRow s f v t‖ ^ 2) ≤
      (derivativeL1 (taperedEnvelope s f) n / Real.sqrt (2 * Real.pi)) ^ 2 *
        (margin ^ (1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  let c := stoppedCenter s v
  obtain ⟨hs, hc⟩ := taperedEnvelope_smooth_compact s hf
  have hB := (Bplus_continuous (hs.continuous.integrable_of_hasCompactSupport hc)).norm
  have hDist : margin ≤ c - a := by dsimp [c]; linarith only [hcenter]
  obtain ⟨hInt, hTail⟩ := tail_on_right hB (fun _ => norm_nonneg _) hn
    (Bplus_weight_norm_le hs hc n) (hm.trans_le hDist) (by norm_num : |(-1 : ℝ)| = 1)
  let w : ℝ → ℝ := fun t => ‖Bplus (taperedEnvelope s f) ((-1 : ℝ) * t)‖ ^ 2
  have hPre : (fun t : ℝ => c - t) ⁻¹' Ioi (c - a) = Iio a := by
    ext t
    simp
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left c
  have hEmb := (Homeomorph.subLeft c).measurableEmbedding
  have hComp : w ∘ (fun t : ℝ => c - t) = fun t => ‖stoppedTimeRow s f v t‖ ^ 2 := by
    funext t
    change ‖Bplus (taperedEnvelope s f) ((-1 : ℝ) * (c - t))‖ ^ 2 =
      ‖Bplus (taperedEnvelope s f) (t - c)‖ ^ 2
    rw [show (-1 : ℝ) * (c - t) = t - c by ring]
  have hi := (hmp.integrableOn_comp_preimage hEmb).2 hInt
  have hEq := hmp.setIntegral_preimage_emb hEmb w (Ioi (c - a))
  change IntegrableOn (w ∘ (fun t : ℝ => c - t)) ((fun t : ℝ => c - t) ⁻¹' Ioi (c - a)) at hi
  change (∫ t in (fun t : ℝ => c - t) ⁻¹' Ioi (c - a), (w ∘ (fun t : ℝ => c - t)) t) =
    ∫ t in Ioi (c - a), w t at hEq
  rw [hPre, hComp, IntegrableOn, restrict_Iio_eq_restrict_Iic] at hi
  rw [hPre, hComp, restrict_Iio_eq_restrict_Iic] at hEq
  refine ⟨hi, hEq.le.trans (hTail.trans ?_)⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_nonpos hm hDist (by linarith : 1 - 2 * (n : ℝ) ≤ 0)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by linarith)) (sq_nonneg _)

/-- At a fixed spectator value, coherent synthesis pays the sum of the
row budgets times the squared norm of the spectator-valued coefficients. -/
theorem stoppedTimeRows_early_sq_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (I : Finset ι) (s : IdleLaw.Setting) (f : ι → Wave) (v : ι → ℝ) (coeff : ι → E)
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) {a : ℝ} (B : ι → ℝ)
    (hB : ∀ i ∈ I, IntegrableOn (fun t => ‖stoppedTimeRow s (f i) (v i) t‖ ^ 2) (Iic a) ∧
      (∫ t in Iic a, ‖stoppedTimeRow s (f i) (v i) t‖ ^ 2) ≤ B i) :
    IntegrableOn (fun t => ‖∑ i ∈ I, stoppedTimeRow s (f i) (v i) t • coeff i‖ ^ 2) (Iic a) ∧
    (∫ t in Iic a, ‖∑ i ∈ I, stoppedTimeRow s (f i) (v i) t • coeff i‖ ^ 2) ≤
      (∑ i ∈ I, B i) * ∑ i ∈ I, ‖coeff i‖ ^ 2 := by
  let D : ℝ := ∑ i ∈ I, ‖coeff i‖ ^ 2
  let W (i : ι) (t : ℝ) : ℂ := stoppedTimeRow s (f i) (v i) t
  have hPoint (t : ℝ) : ‖∑ i ∈ I, W i t • coeff i‖ ^ 2 ≤ D * ∑ i ∈ I, ‖W i t‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖coeff i‖) (fun i => ‖W i t‖))
    simpa only [norm_smul, mul_comm] using norm_sum_le I (fun i => W i t • coeff i)
  have hMajor : IntegrableOn (fun t => D * ∑ i ∈ I, ‖W i t‖ ^ 2) (Iic a) :=
    (integrable_finsetSum I fun i hi => (hB i hi).1).const_mul _
  have hcont : Continuous (fun t => ‖∑ i ∈ I, W i t • coeff i‖ ^ 2) := by
    apply (continuous_finsetSum I fun i hi => ?_).norm.pow
    obtain ⟨hs, hc⟩ := taperedEnvelope_smooth_compact s (hf i hi)
    have hshift : Continuous (fun t : ℝ => t - stoppedCenter s (v i)) :=
      continuous_id.sub continuous_const
    have hcoeff : Continuous (fun _ : ℝ => coeff i) := continuous_const
    exact ((Bplus_continuous
      (hs.continuous.integrable_of_hasCompactSupport hc)).comp hshift).smul hcoeff
  have hInt : IntegrableOn (fun t => ‖∑ i ∈ I, W i t • coeff i‖ ^ 2) (Iic a) := by
    apply hMajor.mono' hcont.aestronglyMeasurable
    exact ae_of_all _ fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint t
  refine ⟨hInt, (integral_mono hInt hMajor hPoint).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ (fun i hi => (hB i hi).1), mul_comm D]
  exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i hi => (hB i hi).2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)


/-- The explicit one-row inverse-power bound at a margin
(κ/4) R^(5/2), for a supplied L¹ frequency derivative budget. -/
theorem stoppedTimeRow_early_sq_rate (s : IdleLaw.Setting) {f : Wave} (hf : ContDiff ℝ ∞ f)
    {n : ℕ} (hn : 0 < n) {a v κ K α B : ℝ} (hκ : 0 < κ)
    (hcenter : a + (κ / 4) * r s.1 ^ (5 / 2 : ℝ) ≤ stoppedCenter s v)
    (hbudget : derivativeL1 (taperedEnvelope s f) n ≤ B * r s.1 ^ (K + α * (n : ℝ))) :
    IntegrableOn (fun t => ‖stoppedTimeRow s f v t‖ ^ 2) (Iic a) ∧
    (∫ t in Iic a, ‖stoppedTimeRow s f v t‖ ^ 2) ≤
      ((B / Real.sqrt (2 * Real.pi)) ^ 2 * (κ / 4) ^ (1 - 2 * (n : ℝ)) /
          (2 * (n : ℝ) - 1)) *
        r s.1 ^ (2 * K + 5 / 2 - (5 - 2 * α) * (n : ℝ)) := by
  let R := r s.1
  let q := 1 - 2 * (n : ℝ)
  let d := 2 * (n : ℝ) - 1
  let e := K + α * (n : ℝ)
  have hR : 0 < R := by dsimp [R]; unfold r; positivity
  have hMargin : 0 < (κ / 4) * R ^ (5 / 2 : ℝ) := by positivity
  have hd : 0 < d := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  obtain ⟨hInt, hTail⟩ := stoppedTimeRow_early_sq_le s hf hn hMargin hcenter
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
        (((κ / 4) * R ^ (5 / 2 : ℝ)) ^ q / d) ≤ _
  have hmpow : ((κ / 4) * R ^ (5 / 2 : ℝ)) ^ q = (κ / 4) ^ q * R ^ ((5 / 2 : ℝ) * q) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  calc
    _ ≤ ((B / Real.sqrt (2 * Real.pi)) ^ 2 * R ^ (e * 2)) *
        (((κ / 4) * R ^ (5 / 2 : ℝ)) ^ q / d) :=
      mul_le_mul_of_nonneg_right hscaled (div_nonneg (Real.rpow_nonneg hMargin.le _) hd.le)
    _ = ((B / Real.sqrt (2 * Real.pi)) ^ 2 * (κ / 4) ^ q / d) *
        (R ^ (e * 2) * R ^ ((5 / 2 : ℝ) * q)) := by rw [hmpow]; ring
    _ = _ := by
      rw [← Real.rpow_add hR, show e * 2 + (5 / 2 : ℝ) * q =
        2 * K + 5 / 2 - (5 - 2 * α) * (n : ℝ) by dsimp only [e, q]; ring]

/-- The stopped old train has a rapid early tail for a polynomial list
of smooth rows from the original crossing interval. The uniform
derivative and list-size bounds are explicit; the coefficients may live
in any complex normed spectator space. -/
theorem stoppedTimeRows_early_sq_rapid {ι θ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (setting : θ → IdleLaw.Setting) (I : θ → Finset ι) (f : θ → ι → Wave)
    (v : θ → ι → ℝ) (a : θ → ℝ)
    (hf : ∀ z i, i ∈ I z → ContDiff ℝ ∞ (f z i))
    {κ K₀ K α P C : ℝ} (hκ : 0 < κ) (hα : α < 5 / 2)
    (hGeometry : ∀ᶠ j in atTop, ∀ z, (setting z).1 = j →
      κ * r j ≤ M (tag (setting z)) ∧ a z ≤ r j ^ (9 / 4 : ℝ) + K₀ * r j ∧
        ∀ i ∈ I z, v z i ∈ stoppedCrossingWindow (setting z))
    (hcard : ∀ᶠ j in atTop, ∀ z, (setting z).1 = j → ((I z).card : ℝ) ≤ C * r j ^ P)
    (hbudget : ∀ n : ℕ, 0 < n → ∃ B ≥ 0, ∀ᶠ j in atTop, ∀ z, (setting z).1 = j →
      ∀ i ∈ I z, derivativeL1 (taperedEnvelope (setting z) (f z i)) n ≤
        B * r j ^ (K + α * (n : ℝ)))
    (L : ℝ) :
    ∃ A ≥ 0, ∀ᶠ j in atTop, ∀ z, (setting z).1 = j → ∀ coeff : ι → E,
      IntegrableOn
        (fun t => ‖∑ i ∈ I z, stoppedTimeRow (setting z) (f z i) (v z i) t • coeff i‖ ^ 2)
        (Iic (a z)) ∧
      (∫ t in Iic (a z), ‖∑ i ∈ I z,
        stoppedTimeRow (setting z) (f z i) (v z i) t • coeff i‖ ^ 2) ≤
        A * r j ^ (-L) * ∑ i ∈ I z, ‖coeff i‖ ^ 2 := by
  have hgap : 0 < 5 - 2 * α := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((2 * K + 5 / 2 + P + L) / (5 - 2 * α)))
  have hn₀ : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
  have horder := (div_lt_iff₀ hgap).mp
    ((le_max_right 0 ((2 * K + 5 / 2 + P + L) / (5 - 2 * α))).trans_lt hn)
  let exponent := 2 * K + 5 / 2 - (5 - 2 * α) * (n : ℝ)
  have hExp : P + exponent ≤ -L := by dsimp [exponent]; linarith
  obtain ⟨B, _, hB⟩ := hbudget n hn₀
  let A := (B / Real.sqrt (2 * Real.pi)) ^ 2 * (κ / 4) ^ (1 - 2 * (n : ℝ)) /
    (2 * (n : ℝ) - 1)
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨max C 0 * A, mul_nonneg (le_max_right _ _) hA, ?_⟩
  filter_upwards [stoppedCenter_gap_eventually hκ K₀, hGeometry, hcard, hB]
    with j hGap hG hC hB' z hz coeff
  obtain ⟨hMass, hDate, hCross⟩ := hG z hz
  have hR : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hR' := zero_lt_one.trans_le hR
  have hrow (i : ι) (hi : i ∈ I z) := stoppedTimeRow_early_sq_rate (setting z) (hf z i hi) hn₀
    (a := a z) (v := v z i) (K := K) (α := α) (B := B) hκ
    (by rw [hz]; exact hGap (setting z) hz hMass (a z) hDate (v z i) (hCross i hi))
    (by rw [hz]; exact hB' z hz i hi)
  obtain ⟨hInt, hTail⟩ := stoppedTimeRows_early_sq_le (I z) (setting z) (f z) (v z)
    coeff (hf z) (fun _ => A * r j ^ exponent) fun i hi => by
      obtain ⟨hiInt, hiTail⟩ := hrow i hi
      exact ⟨hiInt, by rw [hz] at hiTail; exact hiTail⟩
  refine ⟨hInt, hTail.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (max C 0 * r j ^ P) * (A * r j ^ exponent) :=
      mul_le_mul_of_nonneg_right ((hC z hz).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg hR'.le _))) (by positivity)
    _ = max C 0 * A * r j ^ (P + exponent) := by rw [Real.rpow_add hR']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hExp)
      (mul_nonneg (le_max_right _ _) hA)

/-- Integrating over the original spectator measure pays the integrated
squared coefficient norm. The early threshold and row bound can depend on
each spectator value, without any independence assumption. -/
theorem stoppedSpectator_early_sq_le {ι ξ E : Type*} [MeasurableSpace ξ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (μ : Measure ξ)
    (I : Finset ι) (s : ξ → IdleLaw.Setting) (f : ξ → ι → Wave) (v : ξ → ι → ℝ)
    (coeff : ξ → ι → E) (a B : ξ → ℝ)
    (hf : ∀ᵐ z ∂μ, ∀ i ∈ I, ContDiff ℝ ∞ (f z i))
    (hB : ∀ᵐ z ∂μ, ∀ i ∈ I,
      IntegrableOn (fun t => ‖stoppedTimeRow (s z) (f z i) (v z i) t‖ ^ 2) (Iic (a z)) ∧
        (∫ t in Iic (a z), ‖stoppedTimeRow (s z) (f z i) (v z i) t‖ ^ 2) ≤ B z)
    (hMeas : AEStronglyMeasurable (fun z =>
      ∫ t in Iic (a z), ‖∑ i ∈ I, stoppedTimeRow (s z) (f z i) (v z i) t • coeff z i‖ ^ 2) μ)
    (hCoeff : Integrable (fun z => ((I.card : ℝ) * B z) * ∑ i ∈ I, ‖coeff z i‖ ^ 2) μ) :
    Integrable (fun z =>
      ∫ t in Iic (a z), ‖∑ i ∈ I, stoppedTimeRow (s z) (f z i) (v z i) t • coeff z i‖ ^ 2) μ ∧
    (∫ z, (∫ t in Iic (a z),
      ‖∑ i ∈ I, stoppedTimeRow (s z) (f z i) (v z i) t • coeff z i‖ ^ 2) ∂μ) ≤
      ∫ z, ((I.card : ℝ) * B z) * ∑ i ∈ I, ‖coeff z i‖ ^ 2 ∂μ := by
  have hLe : ∀ᵐ z ∂μ, (∫ t in Iic (a z),
      ‖∑ i ∈ I, stoppedTimeRow (s z) (f z i) (v z i) t • coeff z i‖ ^ 2) ≤
        ((I.card : ℝ) * B z) * ∑ i ∈ I, ‖coeff z i‖ ^ 2 := by
    filter_upwards [hf, hB] with z hF hR
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (stoppedTimeRows_early_sq_le I (s z) (f z) (v z) (coeff z) hF (fun _ => B z) hR).2
  have hInt := hCoeff.mono' hMeas (hLe.mono fun z hz => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hz)
  exact ⟨hInt, integral_mono_ae hInt hCoeff hLe⟩

/-- A reached old row inherits the synthesized tail with an independent
squared comparison allowance. This allowance covers the transmitted
kernel and prompt as they occur on the reached row. -/
theorem stoppedEarly_sq_le_of_comparison {E : Type*} [NormedAddCommGroup E]
    (reached reference : ℝ → E) (a : ℝ)
    (hMeas : AEStronglyMeasurable (fun t => ‖reached t‖ ^ 2) (volume.restrict (Iic a)))
    (hError : IntegrableOn (fun t => ‖reached t - reference t‖ ^ 2) (Iic a))
    (hRef : IntegrableOn (fun t => ‖reference t‖ ^ 2) (Iic a)) :
    IntegrableOn (fun t => ‖reached t‖ ^ 2) (Iic a) ∧
    (∫ t in Iic a, ‖reached t‖ ^ 2) ≤
      2 * (∫ t in Iic a, ‖reached t - reference t‖ ^ 2) +
        2 * ∫ t in Iic a, ‖reference t‖ ^ 2 := by
  have hMajor := (hError.const_mul (2 : ℝ)).add (hRef.const_mul (2 : ℝ))
  have hLe (t : ℝ) :
      ‖reached t‖ ^ 2 ≤ 2 * ‖reached t - reference t‖ ^ 2 + 2 * ‖reference t‖ ^ 2 := by
    have hTri : ‖reached t‖ ≤ ‖reached t - reference t‖ + ‖reference t‖ := by
      simpa only [sub_add_cancel] using norm_add_le (reached t - reference t) (reference t)
    exact (pow_le_pow_left₀ (norm_nonneg _) hTri 2).trans
      (by nlinarith only [sq_nonneg (‖reached t - reference t‖ - ‖reference t‖)])
  have hInt := hMajor.mono' hMeas
    (ae_of_all _ fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hLe t)
  refine ⟨hInt, (integral_mono hInt hMajor hLe).trans_eq ?_⟩
  calc
    _ = (∫ t in Iic a, 2 * ‖reached t - reference t‖ ^ 2) +
        (∫ t in Iic a, 2 * ‖reference t‖ ^ 2) :=
      integral_add (hError.const_mul _) (hRef.const_mul _)
    _ = _ := by simp only [integral_const_mul]

end QG.Scalar.Evaporation.ClockJoinStoppedTimeTail
