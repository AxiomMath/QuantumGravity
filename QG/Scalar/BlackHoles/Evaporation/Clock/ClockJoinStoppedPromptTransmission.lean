import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinStoppedPromptDiagonal
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightEnergy
import QG.Scalar.BlackHoles.Barriers.Apertures.OpticsMargins

/-! The stopped Cartesian prompt budget uses the actual transmitted
aperture wave and its incident Lebesgue tail. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.OldPrompt QG.Canonical.ReleasedColumn
open QG.Canonical.Aperture (lightSource path Optics)
open QG.Scalar.Barriers
open scoped Classical InnerProductSpace FourierTransform Topology

namespace QG.Scalar.Evaporation.ClockJoinStoppedPromptTransmission

open ClockJoinStoppedPrompt ClockJoinStoppedPromptDiagonal ClockJoinStoppedTimeTail
open private apertureWaveEnergy_toLp from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightEnergy

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {sched : Schedule}
  {b : QG.Canonical.Aperture.Travel E sched} {l : Tag}

/-- Localized two-port conservation controls the transmitted energy on
any measurable output set by the incident energy on its coordinate image. -/
theorem aperture_transmission_setIntegral_le
    (y : QG.Canonical.Aperture.Optics b l) {U : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate U) v) {g : Wave} (hg : MemLp g 2 volume)
    {D : Set ℝ} (hD : MeasurableSet D) :
    (∫ v in D, ‖(QG.Canonical.Aperture.optics y U g v).1‖^2) ≤
      ∫ v in y.coordinate U '' D, ‖g v‖^2 := by
  let φ := y.coordinate U
  let f := fun v => ‖g v‖^2
  have hf : Integrable f :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hd (v : ℝ) : HasDerivAt φ (deriv φ v) v :=
    (differentiableAt_of_deriv_ne_zero (hp v).ne').hasDerivAt
  have hmono := (strictMono_of_deriv_pos hp).monotone.monotoneOn D
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn hD
    (fun v _ => (hd v).hasDerivWithinAt) hmono f
  have hInt := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hD
    (fun v _ => (hd v).hasDerivWithinAt) hmono f).mp hf.integrableOn
  have hT := (aperture_optical_memLp y hp hg).1
  rw [hchange]
  refine integral_mono ((memLp_two_iff_integrable_sq_norm hT.aestronglyMeasurable).mp hT).integrableOn
    hInt fun v => ?_
  rw [smul_eq_mul, ← aperture_optics_norm y g (hp v).le]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- If the transported output endpoints enclose an incident interval,
the entire omitted energy is paid by the incident tail outside that interval. -/
theorem aperture_transmission_compl_le
    (y : QG.Canonical.Aperture.Optics b l) {U : ℝ}
    (hp : ∀ v, 0 < deriv (y.coordinate U) v) {g : Wave} (hg : MemLp g 2 volume)
    {a d a' d' : ℝ}
    (ha : y.coordinate U a ≤ a') (hd : d' ≤ y.coordinate U d) :
    (∫ v in (Icc a d)ᶜ, ‖(QG.Canonical.Aperture.optics y U g v).1‖^2) ≤
      ∫ v in (Icc a' d')ᶜ, ‖g v‖^2 := by
  refine (aperture_transmission_setIntegral_le y hp hg measurableSet_Icc.compl).trans ?_
  have hmono := strictMono_of_deriv_pos hp
  refine setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall ?_)
  rintro _ ⟨v, hv, rfl⟩ h
  apply hv
  refine ⟨?_, ?_⟩
  · exact hmono.le_iff_le.mp (ha.trans h.1)
  · exact hmono.le_iff_le.mp (h.2.trans hd)

open private optics_label_scales optics_log_ratio_bound aperture_switch_unit
  from QG.Scalar.BlackHoles.Barriers.Apertures.OpticsMargins

/-- The all-date distortion and path bound give both the positive Jacobian and an output
displacement of at most half a dyadic buffer, uniformly on the same explicit shutter and
travel law. -/
theorem explicit_shutter_transport_fit :
    ∃ n : ℕ, ∀ {s : Schedule}, n ≤ s.floor →
      ∀ {b : QG.Canonical.Aperture.Travel E s} {l : Tag},
        QG.Canonical.BH.valid s l →
        (∀ v, 0 ≤ lightSource b (total l) (prompt l) v) →
        Integrable (lightSource b (total l) (prompt l)) →
        (∫ v, lightSource b (total l) (prompt l) v) ≤ total l / M l - 0.97 →
        ∀ y : Optics b l, y.shut = apertureShut l →
        ∀ U v, 0 < deriv (y.coordinate U) v ∧ |y.coordinate U v - v| ≤ r l.1 / 2 := by
  obtain ⟨m, hm⟩ := aperture_coordinate_distortion (E := E) (by norm_num : (0 : ℝ) < 1/2)
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp ((hr.eventually_ge_atTop (84 : ℝ)).and
    (hr.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1/84))))
  refine ⟨max m n, fun {s} hs {b l} hl hnn hi hmass y hShut U v => ?_⟩
  have hd := hm s ((le_max_left _ _).trans hs) b l hl hnn hi hmass y hShut U v
  refine ⟨by have h := (abs_lt.mp hd).1; linarith only [h], ?_⟩
  have ⟨hLarge, hSmall⟩ := hn l.1 ((le_max_right _ _).trans (hs.trans hl.1))
  change ‖Real.log (r l.1)‖ ≤ (1/84 : ℝ) * ‖r l.1‖ at hSmall
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith only [hLarge])),
    Real.norm_of_nonneg (by linarith only [hLarge])] at hSmall
  by_cases hMem : U-v ∈ tsupport y.shut
  · have hR : 16 ≤ r l.1 := by linarith only [hLarge]
    have ⟨hK, hKM, hME, _, hRatio⟩ := optics_label_scales hl hR
    have hm₀ : 0 < M l := zero_lt_one.trans_le (hK.trans hKM)
    have hP := y.window.1 hMem
    have hp₀ : 0 < U-v := (show 0 < K l/8 by linarith only [hK]).trans_le hP.1
    have hPath := aperture_path_abs_bound (hm₀.trans_le hME) hm₀ hRatio hi hnn
      (by linarith only [hmass]) hp₀
    have hLog := optics_log_ratio_bound hl hR hP
    have hSh : y.shut (U-v) ∈ Icc 0 1 := by
      rw [hShut]
      exact apertureOpticsWindow_bounds _ _ _ _ _
    have hη := aperture_switch_unit y (U / (M l)^(3/2:ℝ))
    have hη₂ := pow_le_pow_left₀ hη.1 hη.2 2
    have hCoord : |y.coordinate U v - v| ≤ |path b l U v| := by
      rw [QG.Canonical.Aperture.Optics.coordinate, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg hSh.1, abs_of_nonneg (sq_nonneg _)]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact (mul_le_of_le_one_right hSh.1 (by simpa using hη₂)).trans hSh.2
    exact hCoord.trans (by linarith only [hPath, hLog, hLarge, hSmall])
  · rw [aperture_coordinate_eq_of_notMem_support y U v hMem, sub_self, abs_zero]
    linarith only [hLarge]

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
  {f : Factors x} {B : QG.Canonical.BH.System field f J F}
  (I : QG.Canonical.BH.Inputs B) {R : ℝ}
  {q : ScalarModel.BH.Front.Fine} (hl : QG.Canonical.BH.valid B.clock.s q.1)
  (hu : workingAge q.1 (joinAge R q.1))

/-- The mass, total and prompt weight on the literal incident frequency pulse. -/
def promptWeight (l : Tag) : ℝ := M l * total l * prompt l

/-- The unweighted incident time sample with the same synthesis as the
physical output. The literal prompt weight is carried outside the squared tail. -/
def incidentSample : Wave :=
  QG.Canonical.OpticalFourier.synthesis (QG.Canonical.BH.Front.pulse I.profile q.1 q.2.2)

private theorem stoppedDifference_sq_eq (s : IdleLaw.Setting) {T : Wave}
    (hT : MemLp T 2 volume) :
    ‖hT.toLp T - (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)‖^2 =
      ∫ v in (stoppedCrossingWindow s)ᶜ, ‖T v‖^2 := by
  rw [← MemLp.toLp_sub hT (stoppedTransmission_memLp s hT), ← apertureWaveEnergy_toLp,
    apertureWaveEnergy]
  have hW : MeasurableSet (stoppedCrossingWindow s)ᶜ := measurableSet_Icc.compl
  rw [← integral_indicator hW]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ stoppedCrossingWindow s <;> simp [stoppedTransmission, hv]

theorem exteriorTransmission_sq_eq (s : IdleLaw.Setting) :
    exteriorTransmission I hl hu s ^ 2 =
      ∫ v in (stoppedCrossingWindow s)ᶜ, ‖transmittedPrompt I (R := R) hl v‖^2 :=
  stoppedDifference_sq_eq s (transmittedPrompt_memLp I hl hu)

open private scale scale_quasi angularWave from QG.Canonical.BlackHoles.OpticalFourier

private theorem synthesis_const_smul_ae (a : ℝ) {g : Wave} (hg : MemLp g 2 volume) :
    QG.Canonical.OpticalFourier.synthesis (a • g) =ᵐ[volume]
      a • QG.Canonical.OpticalFourier.synthesis g := by
  rw [QG.Canonical.OpticalFourier.synthesis, dite_eq_left (hg.const_smul a),
    QG.Canonical.OpticalFourier.synthesis, dite_eq_left hg, MemLp.toLp_const_smul]
  let A := Lp.fourierTransformₗᵢ ℝ ℂ
  change angularWave (A (a • hg.toLp g)) =ᵐ[volume] a • angularWave (A (hg.toLp g))
  rw [LinearMapClass.map_smul_of_tower A a]
  filter_upwards [scale_quasi.ae (Lp.coeFn_smul a (A (hg.toLp g)))] with t ht
  change (Real.sqrt scale)⁻¹ • (a • A (hg.toLp g)) (t / scale) =
    a • ((Real.sqrt scale)⁻¹ • A (hg.toLp g) (t / scale))
  rw [ht, Pi.smul_apply]
  exact smul_comm (Real.sqrt scale)⁻¹ a _

include hl in
theorem promptWeight_nonneg : 0 ≤ promptWeight q.1 := by
  have hm := (promptMass_pos hl).le
  have hr : 0 < r q.1.1 := by unfold r; positivity
  have ht : 0 ≤ total q.1 := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.45) hr.le).trans hl.2.1.1
  have hp : 0 ≤ prompt q.1 := le_min hl.2.2.1 (by norm_num)
  exact mul_nonneg (mul_nonneg hm ht) hp

/-- At any age with a positive coordinate derivative, the transmitted
tail on the output window complement is bounded by the same prompt's
incident tail. This only uses the two mapped endpoint inequalities. -/
theorem transmittedPrompt_tail_le (s : IdleLaw.Setting) {a d : ℝ}
    (hp : ∀ v, 0 < deriv ((I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1)) v)
    (ha : (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (-r s.1) ≤ a)
    (hd : d ≤ (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (last (tag s) + r s.1)) :
    (∫ v in (stoppedCrossingWindow s)ᶜ, ‖transmittedPrompt I (R := R) hl v‖^2) ≤
      promptWeight q.1 * (∫ v in (Icc a d)ᶜ, ‖incidentSample I (q := q) v‖^2) := by
  let p := QG.Canonical.BH.Front.pulse I.profile q.1 q.2.2
  let w := Real.sqrt (promptWeight q.1)
  let g := QG.Canonical.OpticalFourier.synthesis (w • p)
  have hpulse : MemLp p 2 volume := I.released.promptSquare q.1 hl q.2.2
  have hg := QG.Canonical.OpticalFourier.synthesis_memLp (hpulse.const_smul w)
  have h := aperture_transmission_compl_le (I.released.optical q.1 hl) hp hg ha hd
  change (∫ v in (stoppedCrossingWindow s)ᶜ, ‖transmittedPrompt I (R := R) hl v‖^2) ≤
    ∫ v in (Icc a d)ᶜ, ‖g v‖^2 at h
  refine h.trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (synthesis_const_smul_ae w hpulse)] with v hv
  change g v = w • incidentSample I (q := q) v at hv
  rw [hv, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (promptWeight_nonneg hl)]

/-- The exterior transmission term in the sealed diagonal is controlled
by the weighted incident tail, at the actual working join. -/
theorem exteriorTransmission_sq_le_incident (s : IdleLaw.Setting) {a d : ℝ}
    (ha : (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (-r s.1) ≤ a)
    (hd : d ≤ (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (last (tag s) + r s.1)) :
    exteriorTransmission I hl hu s ^ 2 ≤
      promptWeight q.1 * (∫ v in (Icc a d)ᶜ, ‖incidentSample I (q := q) v‖^2) := by
  rw [exteriorTransmission_sq_eq]
  exact transmittedPrompt_tail_le I hl s ((I.released.lossless q.1 hl) _ hu).1 ha hd

include hl in
/-- The literal incident pulse is normalized with a factor of frequency.
Its ordinary time L² mass therefore costs at most one inverse band edge. -/
theorem incidentSample_energy_le :
    apertureWaveEnergy (incidentSample I (q := q)) ≤ growth (total q.1) := by
  let p := QG.Canonical.BH.Front.pulse I.profile q.1 q.2.2
  let W := growth (total q.1)
  have hp : MemLp p 2 volume := I.released.promptSquare q.1 hl q.2.2
  have hr : 0 < r q.1.1 := by unfold r; positivity
  have ht : 0 ≤ total q.1 := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.45) hr.le).trans hl.2.1.1
  have hW : 0 < W := QG.Canonical.Aperture.growth_pos ht
  have hSupp := I.released.promptBand q.1 hl q.2.2
  have hNorm : (∫ k, k * ‖p k‖^2) = 1 := (I.profile.unit _ _ _).2
  have hEnergy := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have hMom : Integrable (fun k => k * ‖p k‖^2) := by
    refine (hEnergy.const_mul W).mono' (aestronglyMeasurable_id.mul hEnergy.1) ?_
    filter_upwards with k
    by_cases hk : p k = 0
    · simp [hk]
    · have hb := hSupp (subset_tsupport p hk)
      have hk₀ := (inv_pos.mpr hW).le.trans hb.1
      rw [Real.norm_of_nonneg (mul_nonneg hk₀ (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hb.2 (sq_nonneg _)
  change apertureWaveEnergy (QG.Canonical.OpticalFourier.synthesis p) ≤ W
  rw [aperture_synthesis_energy hp, apertureWaveEnergy, ← mul_one W, ← hNorm, ← integral_const_mul]
  refine integral_mono hEnergy (hMom.const_mul W) fun k => ?_
  by_cases hk : p k = 0
  · simp [hk]
  · have hb := hSupp (subset_tsupport p hk)
    have hEdge : 1 ≤ W * k := by
      simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hW).mp hb.1
    calc
      ‖p k‖^2 = 1 * ‖p k‖^2 := (one_mul _).symm
      _ ≤ (W * k) * ‖p k‖^2 := mul_le_mul_of_nonneg_right hEdge (sq_nonneg _)
      _ = W * (k * ‖p k‖^2) := mul_assoc _ _ _

/-- A measured incident moment pays the omitted output whenever the
transported window contains the symmetric incident buffer. The exponent
and moment are explicit, so uniform power estimates can be supplied per dyad. -/
theorem transmittedPrompt_tail_le_moment (s : IdleLaw.Setting) {a : ℝ} (ha : 0 < a)
    (hp : ∀ v, 0 < deriv ((I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1)) v)
    (hLeft : (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (-r s.1) ≤ -a)
    (hRight : a ≤ (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (last (tag s) + r s.1))
    (n : ℕ) (hMoment : Integrable (fun v => |v|^n * ‖incidentSample I (q := q) v‖^2)) :
    (∫ v in (stoppedCrossingWindow s)ᶜ, ‖transmittedPrompt I (R := R) hl v‖^2) ≤
      promptWeight q.1 * ((∫ v, |v|^n * ‖incidentSample I (q := q) v‖^2) / a^n) := by
  refine (transmittedPrompt_tail_le I hl s hp hLeft hRight).trans ?_
  apply mul_le_mul_of_nonneg_left _ (promptWeight_nonneg hl)
  let g := incidentSample I (q := q)
  let D := (Icc (-a) a)ᶜ
  have hg : MemLp g 2 volume :=
    QG.Canonical.OpticalFourier.synthesis_memLp (I.released.promptSquare q.1 hl q.2.2)
  have hD : MeasurableSet D := measurableSet_Icc.compl
  have hpow : 0 < a^n := pow_pos ha n
  have hle : (∫ v in D, ‖g v‖^2) ≤ ∫ v in D, (a^n)⁻¹ * (|v|^n * ‖g v‖^2) := by
    refine setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm
      hg.aestronglyMeasurable).mp hg).integrableOn
      (hMoment.const_mul _).integrableOn hD fun v hv => ?_
    have hva : a ≤ |v| := le_of_not_ge (fun h => hv (abs_le.mp h))
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hpow).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hva n) (sq_nonneg _)
  refine hle.trans ?_
  rw [div_eq_inv_mul, ← integral_const_mul]
  exact setIntegral_le_integral (hMoment.const_mul _) (Eventually.of_forall fun v => by positivity)

/-- The same localized bound in the squared budget of the Cartesian
diagonal. The frequency replacement and symbol terms are retained. -/
theorem promptTimeBudget_le_incident (hR : 0 < R) (s : IdleLaw.Setting) {χ : Wave}
    (hχ : Measurable χ) (hχ₁ : ∀ k, ‖χ k‖ ≤ 1) (n : ℕ) (margin : ℝ)
    {a d : ℝ}
    (ha : (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (-r s.1) ≤ a)
    (hd : d ≤ (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (last (tag s) + r s.1)) :
    promptTimeBudget I hR hl hu s hχ hχ₁ n margin ≤
      4 * (promptWeight q.1 * (∫ v in (Icc a d)ᶜ, ‖incidentSample I (q := q) v‖^2)) +
      4 * stoppedMaskDiscrepancy I hR hl hu s hχ hχ₁ ^ 2 +
      2 * stoppedSymbolBudget s χ (transmittedPrompt I (R := R) hl) n margin := by
  unfold promptTimeBudget
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (exteriorTransmission_sq_le_incident I hl hu s ha hd)
      (by norm_num : (0 : ℝ) ≤ 4)) le_rfl) le_rfl

variable (hR : 0 < R)

include hR in
/-- The installed flight already supplies the literal transmitted prompt
at every horizontal age, including its distinguished opening. -/
theorem transmittedPrompt_memLp_of_horizontal
    (hAge : joinAge R q.1 ∈ QG.Canonical.Horizontal.ages q.1) :
    MemLp (transmittedPrompt I (R := R) hl) 2 volume :=
  ((I.released.row R hR q.1 hl q.2.2).flight.opticalThroughOpening _ hAge _
    (QG.Canonical.OpticalFourier.synthesis_memLp
      ((I.released.promptSquare q.1 hl q.2.2).const_smul _))).1

theorem travelling_eq_transmittedPrompt_of_horizontal
    (hAge : joinAge R q.1 ∈ QG.Canonical.Horizontal.ages q.1) :
    QG.Canonical.OldPrompt.travelling I R hR q hl =
      atJoin c R q.1 (radialMode (c := c) B.H (M q.1) monopole
        (frequencyCut {k | QG.Canonical.Aperture.chartBand q.1 k}
          (QG.Canonical.OpticalFourier.analysis (transmittedPrompt I (R := R) hl)))) := by
  unfold QG.Canonical.OldPrompt.travelling
  dsimp only
  rw [(I.released.row R hR q.1 hl q.2.2).flight.promptThroughOpening _ hAge,
    (I.released.row R hR q.1 hl q.2.2).flight.chart]
  rfl

theorem matched_opening_mem_horizontal (s : IdleLaw.Setting)
    (hAge : joinAge R q.1 = opens s) (hKey : key q.1 = s) :
    joinAge R q.1 ∈ QG.Canonical.Horizontal.ages q.1 := by
  rw [hAge, ← hKey]
  exact QG.Canonical.Horizontal.opening_mem q.1

/-- The squared L² exterior error at the matched opening, with domain
supplied by the installed flight and transport supplied by the derivative
of its actual coordinate. -/
theorem openingExterior_sq_le_incident (s : IdleLaw.Setting)
    (hAge : joinAge R q.1 = opens s) (hKey : key q.1 = s)
    {a d : ℝ}
    (hp : ∀ v, 0 < deriv ((I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1)) v)
    (ha : (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (-r s.1) ≤ a)
    (hd : d ≤ (I.released.optical q.1 hl).coordinate
      (joinAge R q.1 / M q.1) (last (tag s) + r s.1)) :
    let T := transmittedPrompt I (R := R) hl
    let hT := transmittedPrompt_memLp_of_horizontal I hl hR (matched_opening_mem_horizontal s hAge hKey)
    ‖hT.toLp T - (stoppedTransmission_memLp s hT).toLp (stoppedTransmission s T)‖^2 ≤
      promptWeight q.1 * (∫ v in (Icc a d)ᶜ, ‖incidentSample I (q := q) v‖^2) := by
  dsimp only
  rw [stoppedDifference_sq_eq]
  exact transmittedPrompt_tail_le I hl s hp ha hd

/-- A half-dyad displacement leaves a symmetric incident buffer of
radius r/2, even when the distinct optical endpoints both move. -/
theorem transmittedPrompt_tail_le_dyadic_moment (s : IdleLaw.Setting) (hDyad : q.1.1 = s.1)
    (hFit : ∀ v, let φ := (I.released.optical q.1 hl).coordinate (joinAge R q.1 / M q.1)
      0 < deriv φ v ∧ |φ v - v| ≤ r q.1.1 / 2)
    (n : ℕ) (hMoment : Integrable (fun v => |v|^n * ‖incidentSample I (q := q) v‖^2)) :
    (∫ v in (stoppedCrossingWindow s)ᶜ, ‖transmittedPrompt I (R := R) hl v‖^2) ≤
      promptWeight q.1 * ((∫ v, |v|^n * ‖incidentSample I (q := q) v‖^2) / (r s.1 / 2)^n) := by
  have hr : 0 < r s.1 / 2 := by unfold r; positivity
  apply transmittedPrompt_tail_le_moment I hl s hr (fun v => (hFit v).1) _ _ n hMoment
  · have h := (abs_le.mp (hFit (-r s.1)).2).2
    rw [hDyad] at h
    linarith only [h]
  · have h := (abs_le.mp (hFit (last (tag s) + r s.1)).2).1
    rw [hDyad] at h
    have hlast : 0 ≤ last (tag s) := by unfold last; positivity
    linarith only [h, hlast]

include hl in
/-- The literal matched opening is past the domain of the installed
prompt flight at every positive dyadic index. -/
theorem not_workingAge_of_matched_opening (s : IdleLaw.Setting) (hs : 0 < s.1)
    (hAge : joinAge R q.1 = opens s) (hMass : M q.1 = M (tag s)) :
    ¬ workingAge q.1 (joinAge R q.1) := by
  have hm := (promptMass_pos hl).ne'
  have hr : (2 : ℝ) ≤ r s.1 := by
    unfold r
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hs)
  have hp := Real.rpow_lt_rpow_of_exponent_lt ((by norm_num : (1 : ℝ) < 2).trans_le hr)
    (by norm_num : (1 : ℝ) < 3 / 2)
  rw [Real.rpow_one] at hp
  intro hw
  have h := hw.2
  change joinAge R q.1 / M q.1 ≤ last q.1 + 2 at h
  rw [hAge, opens, ← hMass, mul_div_cancel_left₀ _ hm] at h
  rw [show last q.1 = last (tag s) by simp only [last, hMass]] at h
  linarith only [h, hp, hr]

end QG.Scalar.Evaporation.ClockJoinStoppedPromptTransmission
