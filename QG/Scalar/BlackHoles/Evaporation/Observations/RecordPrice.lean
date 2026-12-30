import QG.Canonical.BlackHoles.Flux
import QG.Canonical.BlackHoles.ClockRun
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOptics

/-! Volume V · Grid charges and retimed old-leg prices for the terminal autonomous record.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (Barrier Radius M K r Letters)
open QG.ScalarModel.BH.IdleLaw (Smoother spacing threshold mass tag opens quadratic)
open QG.Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : QG.ScalarModel.BH.Body.Calibration b} {Y : QG.ScalarModel.BH.Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {R : ℝ} {h : R ≥ A.first}
  {Z : Sorted N A i h} {G : Smoother}

/-- The lower endpoint in the active-key interval is nonnegative. -/
theorem liveSpacing_nonneg (s : Live B) : 0 ≤ spacing s.val := by
  have hr : 0 ≤ QG.ScalarModel.BH.r s.val.1 := by unfold QG.ScalarModel.BH.r; positivity
  have ht : 0 ≤ s.val.2.1 := (mul_nonneg (by norm_num) hr).trans s.property.2.1.1
  exact div_nonneg (by positivity) (mul_nonneg ht (sq_nonneg _))

/-- The actual opening includes the threshold certificate of its partner crossing. -/
theorem opening_initialHigh (s : Live B) (P : QG.Canonical.BH.IdleLaw.Opening B s.val) :
    threshold s.val < mass s.val P.initial :=
  P.crossing.initialHigh

/-- A completed record carries exactly its opening grid price. -/
theorem gridEnergy_eq_entryPrice (T : Table B) (s : Live B)
    (u : QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)) :
    gridEnergy s (T.atKey s) u = entryPrice s T :=
  gridEnergy_price s (T.atKey s) u (liveSpacing_nonneg s) (opening_initialHigh s _)

/-- The count signal charges the opening once for each resolved outcome, with the
actual count weights left intact. -/
theorem gridSignal_eq_countWeights (P : Photo G Z) (v : Letters.E) :
    signal P v (fun s u => gridEnergy s (T.atKey s) u) =
      ∑ s ∈ Z.settings, (∑ l, freqWeight P v s l) * entryPrice s T := by
  simp only [signal, gridEnergy_eq_entryPrice, Finset.sum_mul]


/-- The frozen terminal optical coordinate is globally invertible. -/
def opticalCoordinate {s : Live B}
    (optics : QG.Canonical.Aperture.Optics B.travel (tag s.val))
    (hpos : ∀ v, 0 < deriv (optics.coordinate (opens s.val / M (tag s.val))) v) :
    ℝ ≃o ℝ :=
  (strictMono_of_deriv_pos hpos).orderIsoOfSurjective _
    (QG.Scalar.Barriers.aperture_coordinate_surjective optics
      (continuous_iff_continuousAt.mpr fun v =>
        (differentiableAt_of_deriv_ne_zero (hpos v).ne').continuousAt))

private theorem liveOpticalMass_pos (s : Live B) : 0 < M (tag s.val) := by
  have hr : 0 < r s.val.1 := by unfold r; positivity
  have hl : (0.45 : ℝ) * r s.val.1 ≤ s.val.2.1 := s.property.2.1.1
  have ht : 0 < s.val.2.1 := (mul_pos (by norm_num) hr).trans_le hl
  change 0 < s.val.2.1 * (1 - min s.val.2.2 (1/16))
  have hp : min s.val.2.2 (1/16) ≤ (1/16 : ℝ) := min_le_right _ _
  exact mul_pos ht (by linarith)

section Retiming

variable {s : Live B}
  (optics : QG.Canonical.Aperture.Optics B.travel (tag s.val))
  (hpos : ∀ v, 0 < deriv (optics.coordinate (opens s.val / M (tag s.val))) v)


/-- Fourier distance recovered at the frozen age and the retimed arrival. -/
def fourierDistance (a t : ℝ) :=
  (opens s.val) - (M (tag s.val)) * (opticalCoordinate optics hpos).symm ((t - a) / (M (tag s.val)))

private theorem fourierDistance_retime (a d : ℝ) :
    fourierDistance optics hpos a (retime B s optics a d) = d := by
  have hm := (liveOpticalMass_pos s).ne'
  simp only [fourierDistance, retime]
  have he (v : ℝ) : (a + (M (tag s.val)) * v - a) / (M (tag s.val)) = v := by
    field_simp [hm]
    ring
  rw [he]
  change (opens s.val) - (M (tag s.val)) * (opticalCoordinate optics hpos).symm
    ((opticalCoordinate optics hpos) (((opens s.val) - d) / (M (tag s.val)))) = d
  rw [OrderIso.symm_apply_apply]
  field_simp [hm]
  ring

private theorem retime_fourierDistance (a t : ℝ) :
    retime B s optics a (fourierDistance optics hpos a t) = t := by
  have hm := (liveOpticalMass_pos s).ne'
  simp only [fourierDistance, retime]
  have he (v : ℝ) : ((opens s.val) - ((opens s.val) - (M (tag s.val)) * v)) / (M (tag s.val)) = v := by
    field_simp [hm]
    ring
  rw [he]
  change a + (M (tag s.val)) * (opticalCoordinate optics hpos)
    ((opticalCoordinate optics hpos).symm ((t - a) / (M (tag s.val)))) = t
  rw [OrderIso.apply_symm_apply]
  field_simp [hm]
  ring

private def opticalJacobian (d : ℝ) :=
  deriv (optics.coordinate (opens s.val / M (tag s.val))) (((opens s.val) - d) / (M (tag s.val)))

include hpos in
private theorem retime_hasDerivAt (a d : ℝ) :
    HasDerivAt (retime B s optics a) (-opticalJacobian optics d) d := by
  have hm := (liveOpticalMass_pos s).ne'
  have hinner : HasDerivAt (fun v => ((opens s.val) - v) / (M (tag s.val))) (-1 / (M (tag s.val))) d := by
    simpa using ((hasDerivAt_id d).const_sub (opens s.val)).div_const (M (tag s.val))
  have hcoord := (differentiableAt_of_deriv_ne_zero
    (hpos (((opens s.val) - d) / (M (tag s.val)))).ne').hasDerivAt
  have hderiv := ((hcoord.comp d hinner).const_mul (M (tag s.val))).const_add a
  convert hderiv using 1
  · rfl
  · unfold opticalJacobian
    field_simp [hm]

/-- Push the raw energy at fixed age to retarded time with its absolute
Jacobian. The input is an energy density in physical Fourier distance. -/
def retimedDensity (raw : ℝ → ℝ → ℝ) (a t : ℝ) :=
  raw a (fourierDistance optics hpos a t) /
    opticalJacobian optics (fourierDistance optics hpos a t)

theorem retimedDensity_nonneg {raw : ℝ → ℝ → ℝ} (hraw : ∀ a d, 0 ≤ raw a d) (a t : ℝ) :
    0 ≤ retimedDensity optics hpos raw a t :=
  div_nonneg (hraw _ _) (hpos _).le

private theorem mul_retimedDensity (raw : ℝ → ℝ → ℝ) (a d : ℝ) :
    |(-opticalJacobian optics d)| * retimedDensity optics hpos raw a (retime B s optics a d) =
      raw a d := by
  unfold retimedDensity
  rw [fourierDistance_retime, abs_neg, abs_of_pos (show 0 < opticalJacobian optics d from hpos _)]
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (hpos _).ne'

/-- Every measurable event is dated by the preimage of the actual optical coordinate. -/
theorem retimedDensity_event (raw : ℝ → ℝ → ℝ) (a : ℝ)
    {U : Set ℝ} (hU : MeasurableSet U) :
    ∫ t in U, retimedDensity optics hpos raw a t =
      ∫ d in (retime B s optics a ⁻¹' U), raw a d := by
  have hcont : Continuous (retime B s optics a) :=
    continuous_iff_continuousAt.mpr fun d => (retime_hasDerivAt optics hpos a d).continuousAt
  have hinj : Function.Injective (retime B s optics a) :=
    (show Function.LeftInverse (fourierDistance optics hpos a) (retime B s optics a) from
      fourierDistance_retime optics hpos a).injective
  have hsurj : Function.Surjective (retime B s optics a) := fun t =>
    ⟨_, retime_fourierDistance optics hpos a t⟩
  conv_lhs => rw [← image_preimage_eq U hsurj]
  rw [integral_image_eq_integral_abs_deriv_smul (hcont.measurable hU)
    (fun d _ => (retime_hasDerivAt optics hpos a d).hasDerivWithinAt) hinj.injOn]
  simp only [smul_eq_mul, mul_retimedDensity]

private theorem fourierDistance_continuous :
    Continuous (fun q : ℝ × ℝ => fourierDistance optics hpos q.1 q.2) := by
  unfold fourierDistance
  exact continuous_const.sub (continuous_const.mul
    ((opticalCoordinate optics hpos).symm.continuous.comp
      ((continuous_snd.sub continuous_fst).div_const _)))

/-- Borel measurability follows from the optical inverse and its derivative. -/
theorem retimedDensity_measurable {raw : ℝ → ℝ → ℝ} (hraw : Measurable (Function.uncurry raw)) :
    Measurable (Function.uncurry (retimedDensity optics hpos raw)) := by
  have hd := (fourierDistance_continuous optics hpos).measurable
  have hj : Measurable (opticalJacobian optics) :=
    (measurable_deriv (f := optics.coordinate (opens s.val / M (tag s.val)))).comp
      ((continuous_const.sub continuous_id).div_const _).measurable
  exact (hraw.comp (measurable_fst.prodMk hd)).div (hj.comp hd)

private theorem retimedDensity_integrableAt_iff (raw : ℝ → ℝ → ℝ) (a : ℝ) :
    Integrable (retimedDensity optics hpos raw a) ↔ Integrable (raw a) := by
  have hinj : Function.Injective (retime B s optics a) :=
    (show Function.LeftInverse (fourierDistance optics hpos a) (retime B s optics a) from
      fourierDistance_retime optics hpos a).injective
  have hsurj : Function.Surjective (retime B s optics a) := fun t =>
    ⟨_, retime_fourierDistance optics hpos a t⟩
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun d _ => (retime_hasDerivAt optics hpos a d).hasDerivWithinAt) hinj.injOn
    (retimedDensity optics hpos raw a)
  rw [image_univ, hsurj.range_eq, integrableOn_univ] at he
  simpa only [integrableOn_univ, smul_eq_mul, mul_retimedDensity] using he

/-- Absolute energy is preserved by the change of distance at each age. -/
theorem retimedDensity_integrable {raw : ℝ → ℝ → ℝ} (hraw : Measurable (Function.uncurry raw))
    (hint : Integrable (Function.uncurry raw)) :
    Integrable (Function.uncurry (retimedDensity optics hpos raw)) := by
  apply (integrable_prod_iff (retimedDensity_measurable optics hpos hraw).aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hint.prod_right_ae] with a ha
    exact (retimedDensity_integrableAt_iff optics hpos raw a).2 ha
  · have he (a : ℝ) : (∫ t, ‖retimedDensity optics hpos raw a t‖) = ∫ d, ‖raw a d‖ := by
      have ht (t : ℝ) :
          ‖retimedDensity optics hpos raw a t‖ =
            retimedDensity optics hpos (fun a d => ‖raw a d‖) a t := by
        unfold retimedDensity
        rw [norm_div, Real.norm_eq_abs (opticalJacobian optics _),
          abs_of_pos (show 0 < opticalJacobian optics _ from hpos _)]
      simp_rw [ht]
      simpa only [preimage_univ, Measure.restrict_univ] using
        retimedDensity_event optics hpos (fun a d => ‖raw a d‖) a MeasurableSet.univ
    exact hint.integral_norm_prod_left.congr (Eventually.of_forall fun a => (he a).symm)

include hpos in
private theorem coordinate_deriv_lower
    (hc : Continuous (deriv (optics.coordinate (opens s.val / M (tag s.val))))) :
    ∃ j₀ > (0 : ℝ), ∀ v, j₀ ≤ deriv (optics.coordinate (opens s.val / M (tag s.val))) v := by
  let U := opens s.val / M (tag s.val)
  let lo := U - M (tag s.val) ^ (5/2 : ℝ)
  let hi := U - K (tag s.val) / 8
  have hn : (Icc (min lo hi) (max lo hi)).Nonempty :=
    ⟨lo, min_le_left _ _, le_max_left _ _⟩
  obtain ⟨v₀, _, hv₀⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  refine ⟨min 1 (deriv (optics.coordinate U) v₀), lt_min one_pos (hpos v₀), fun v => ?_⟩
  by_cases hv : v ∈ Icc (min lo hi) (max lo hi)
  · exact (min_le_right _ _).trans (hv₀ hv)
  · let W := {z | U - z ∉ Icc (K (tag s.val)/8) (M (tag s.val) ^ (5/2 : ℝ))}
    have hW : IsOpen W := isClosed_Icc.isOpen_compl.preimage (continuous_const.sub continuous_id)
    have hvW : v ∈ W := by
      intro hv'
      apply hv
      have hlo : lo ≤ v := by dsimp [lo]; linarith [hv'.2]
      have hhi : v ≤ hi := by dsimp [hi]; linarith [hv'.1]
      exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩
    have he : optics.coordinate U =ᶠ[𝓝 v] id := by
      filter_upwards [hW.mem_nhds hvW] with z hz
      exact QG.Scalar.Barriers.aperture_coordinate_eq_of_notMem_support optics U z
        (fun hm => hz (optics.window.1 hm))
    rw [he.deriv_eq, deriv_id]
    exact min_le_left _ _

set_option maxHeartbeats 800000 in
/-- Joint integrability, integrability at each date, and continuous aggregate
from the undated energy and an integrable uniform age envelope. -/
theorem retimedDensity_regular {raw : ℝ → ℝ → ℝ} (hraw : Measurable (Function.uncurry raw))
    (hint : Integrable (Function.uncurry raw))
    (hc : Continuous (deriv (optics.coordinate (opens s.val / M (tag s.val)))))
    (hcont : ∀ᵐ a ∂volume, Continuous (raw a))
    {bound : ℝ → ℝ} (hb : Integrable bound)
    (hbound : ∀ᵐ a ∂volume, ∀ d, ‖raw a d‖ ≤ bound a) :
    Integrable (Function.uncurry (retimedDensity optics hpos raw)) ∧
      (∀ t, Integrable (fun a => retimedDensity optics hpos raw a t)) ∧
      Continuous (fun t => ∫ a, retimedDensity optics hpos raw a t) := by
  obtain ⟨j₀, hj₀, hj⟩ := coordinate_deriv_lower optics hpos hc
  have hJ : Continuous (opticalJacobian optics) :=
    hc.comp ((continuous_const.sub continuous_id).div_const _)
  have hmeas (t : ℝ) :
      AEStronglyMeasurable (fun a => retimedDensity optics hpos raw a t) volume :=
    ((retimedDensity_measurable optics hpos hraw).comp measurable_prodMk_right).aestronglyMeasurable
  have hdom (t : ℝ) : ∀ᵐ a ∂volume, ‖retimedDensity optics hpos raw a t‖ ≤ bound a / j₀ := by
    filter_upwards [hbound] with a ha
    unfold retimedDensity
    rw [norm_div, Real.norm_eq_abs (opticalJacobian optics _),
      abs_of_pos (show 0 < opticalJacobian optics _ from hpos _)]
    let d := fourierDistance optics hpos a t
    exact div_le_div₀ ((norm_nonneg (raw a d)).trans (ha d)) (ha d) hj₀ (hj _)
  have htime : ∀ᵐ a ∂volume, Continuous (retimedDensity optics hpos raw a) := by
    filter_upwards [hcont] with a ha
    have hd : Continuous (fourierDistance optics hpos a) :=
      (fourierDistance_continuous optics hpos).comp
        (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (a,t)))
    exact (ha.comp hd).div (hJ.comp hd) fun _ => (hpos _).ne'
  have henv : Integrable (fun a => bound a / j₀) := hb.div_const _
  exact ⟨retimedDensity_integrable optics hpos hraw hint,
    fun t => henv.mono' (hmeas t) (hdom t),
    continuous_of_dominated hmeas hdom henv htime⟩

end Retiming

/-- Canonical old flux is a finite sum over the occupied terminal settings. -/
theorem oldFlux_regular (O : HistoryRead Z) (v : Letters.E) :
    Integrable (oldFlux O v) ∧ Continuous (oldFlux O v) := by
  exact ⟨integrable_finsetSum _ fun s hs => (O.regular s hs v).1.integral_prod_right,
    continuous_finsetSum _ fun s hs => (O.regular s hs v).2.2⟩

set_option maxHeartbeats 800000 in
/-- The event restored from the undated raw read is tested against the
same age, offset, Haar frame and sign fibres as the terminal read. -/
theorem retimedDensity_eq_history (O : HistoryRead Z) (s : Live B) (hs : s ∈ Z.settings)
    (v : Letters.E) {raw : ℝ → ℝ → ℝ} (hraw : Measurable (Function.uncurry raw))
    (hint : Integrable (Function.uncurry raw))
    (hc : Continuous (deriv ((O.optics s).coordinate (opens s.val / M (tag s.val)))))
    (hcont : ∀ᵐ a ∂volume, Continuous (raw a))
    {bound : ℝ → ℝ} (hb : Integrable bound)
    (hbound : ∀ᵐ a ∂volume, ∀ d, ‖raw a d‖ ≤ bound a)
    (rawEvent : ∀ U : Set ℝ, MeasurableSet U →
      ∃ Q : ℝ → Op x.H,
        (∀ a, quadratic x ⌈R^5⌉₊ (oldForm B s (O.optics s) O.lines R a U) (Q a)) ∧
        ∀ᵐ a ∂volume, (∫ d in retime B s (O.optics s) a ⁻¹' U, raw a d) =
          ∫ X, ∫ g, ∫ h, (ev (Z.view s (Z.state v) ((a,X),g,h))
            ((T.atKey s).join.joint.left.pull (Q a))).re
            ∂Measure.count ∂(T.atKey s).frame.μ ∂volume) :
    (fun t => ∫ a, retimedDensity (O.optics s) (O.frozenCoordinate s hs).1 raw a t) =
      fun t => ∫ a, O.density s v a t := by
  let hpos := (O.frozenCoordinate s hs).1
  obtain ⟨hi, _, ci⟩ := retimedDensity_regular (O.optics s) hpos hraw hint hc hcont hb hbound
  obtain ⟨ho, _, co⟩ := O.regular s hs v
  apply integratedUnique hi ho ci co
  intro U hU
  obtain ⟨Q, hQ, hq⟩ := rawEvent U hU
  obtain ⟨P, hP, hp⟩ := O.restore s hs U hU
  have he : Q = P := funext fun a => uniqueOptics (hQ a) (hP a)
  rw [he] at hq
  filter_upwards [hq, hp v] with a hqa hpa
  exact (retimedDensity_event (O.optics s) hpos raw a hU).trans (hqa.trans hpa.symm)

/-- The grid mean differs from the entrance mean only by the count-weight
deficit on each setting. -/
theorem gridSignal_error_le (P : Photo G Z) (v : Letters.E) :
    |signal P v (fun s u => gridEnergy s (T.atKey s) u) -
      ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T| ≤
      ∑ s ∈ Z.settings, |(∑ l, freqWeight P v s l) - Z.weight s v| * entryPrice s T := by
  rw [gridSignal_eq_countWeights, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ s ∈ Z.settings,
        |((∑ l, freqWeight P v s l) - Z.weight s v) * entryPrice s T| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have hprice : 0 ≤ entryPrice s T :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (liveSpacing_nonneg s))
          (T.atKey s).d.allowed.2.2.2.2.2.2.2.2.1.le
      rw [abs_mul, abs_of_nonneg hprice]

private theorem record_levels_antitone {s : Live B} {P : QG.Canonical.BH.IdleLaw.Opening B s.val}
    (u : QG.Canonical.BH.IdleLaw.Record (s := s) P) : Antitone u.m :=
  antitone_nat_of_succ_le fun a => by have := u.down a; omega

/-- If a record empties at a strictly positive level, there is only one
such transition, including when the record has padded zero levels. -/
theorem record_terminalSlot_unique {s : Live B} {P : QG.Canonical.BH.IdleLaw.Opening B s.val}
    (u : QG.Canonical.BH.IdleLaw.Record (s := s) P) {a d : ℕ}
    (ha : 0 < u.m a ∧ u.m (a+1) = 0) (hd : 0 < u.m d ∧ u.m (d+1) = 0) : a = d := by
  have h := record_levels_antitone u
  rcases lt_trichotomy a d with had | had | had
  · have hd0 := h (show a+1 ≤ d by omega)
    omega
  · exact had
  · have ha0 := h (show d+1 ≤ a by omega)
    omega

/-- The actual terminal count projection identifies a unique emptying
date for each resolved record. -/
theorem countedDates_existsUnique_slot (P : Photo G Z) (hd : countedDates Z P)
    (s : Live B) (hs : s ∈ Z.settings) (l : Fin (P.counts s).n) :
    ∃! a : ℕ, a < (T.atKey s).noSlots ∧
      let u := (P.counts s).result l
      0 < u.m a ∧ u.m (a+1) = 0 := by
  obtain ⟨a, ha, hpos, hzero, _⟩ := hd s hs l
  exact ⟨a, ⟨ha, hpos, hzero⟩,
    fun k hk => record_terminalSlot_unique ((P.counts s).result l) hk.2 ⟨hpos, hzero⟩⟩

/-- Summing the departed high-group price over slots is the mean of one
high-group price per resolved record, when the slot read has been restored. -/
theorem lastEnergy_eq_record_mean (O : HistoryRead Z) (P : Photo G Z) (v : Letters.E)
    (slot : ∀ s, Fin (P.counts s).n → ℕ)
    (terminal : ∀ s ∈ Z.settings, ∀ l, slot s l < (T.atKey s).noSlots ∧
      let u := (P.counts s).result l
      0 < u.m (slot s l) ∧ u.m (slot s l + 1) = 0)
    (price : ∀ s, Fin (P.counts s).n → ℝ)
    (restored : ∀ s ∈ Z.settings, ∀ a < (T.atKey s).noSlots,
      O.clock s a v = ∑ l, if a = slot s l then price s l else 0) :
    lastEnergy O v = ∑ s ∈ Z.settings, ∑ l, price s l := by
  unfold lastEnergy
  apply Finset.sum_congr rfl
  intro s hs
  calc
    _ = ∑ a ∈ Finset.range (T.atKey s).noSlots,
        ∑ l, if a = slot s l then price s l else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact restored s hs a (Finset.mem_range.mp ha)
    _ = ∑ l, price s l := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      simp [Finset.mem_range.mpr (terminal s hs l).1]

/-- Restricting the old read to its setting-dependent late edge gives
an integrable age mean, with no continuity assumption on the edge. -/
theorem lateTail_integrable (O : HistoryRead Z) {s : Live B} (hs : s ∈ Z.settings)
    (v : Letters.E) :
    Integrable (fun a => ∫ t in Ici (a + M (tag s.val) *
      (QG.ScalarModel.BH.last (tag s.val) + r s.val.1)), O.density s v a t) := by
  let edge := M (tag s.val) * (QG.ScalarModel.BH.last (tag s.val) + r s.val.1)
  let U := {q : ℝ × ℝ | q.1 + edge ≤ q.2}
  have hU : MeasurableSet U := measurableSet_le (measurable_fst.add measurable_const) measurable_snd
  have hI := ((O.regular s hs v).1.indicator hU).integral_prod_left
  convert hI using 1
  funext a
  rw [← integral_indicator measurableSet_Ici]
  congr 1

/-- The book's two balances follow from the independently measured grid
and frequency means and an input balance using the opening mean. -/
theorem terminalBalance_error {old grid actual group input entrance : ℝ}
    {gridErr actualErr balanceErr tolerance : ℝ}
    (hg : |grid - entrance| ≤ gridErr) (ha : |actual - entrance| ≤ actualErr)
    (hb : |old + entrance + group - input| ≤ balanceErr)
    (hbudget : 2 * (gridErr + actualErr + balanceErr) ≤ tolerance) :
    |grid - entrance| + |old + grid + group - input| + |actual - entrance| +
      |old + actual + group - input| ≤ tolerance := by
  have hgrid : |old + grid + group - input| ≤ balanceErr + gridErr := by
    rw [show old + grid + group - input =
      old + entrance + group - input + (grid - entrance) by ring]
    exact (abs_add_le _ _).trans (add_le_add hb hg)
  have hactual : |old + actual + group - input| ≤ balanceErr + actualErr := by
    rw [show old + actual + group - input =
      old + entrance + group - input + (actual - entrance) by ring]
    exact (abs_add_le _ _).trans (add_le_add hb ha)
  linarith

/-- Conditional terminal accounting on the shared sorted record and
balance. The actual frequency and live clock estimates come from the
physical reads, and the count errors are charged before summing. -/
theorem lastSum_of_terminal_calibration (O : HistoryRead Z) (P : Photo G Z) (E : Balance N R)
    (q ε d C : ℝ) {gridErr actualErr balanceErr : ℝ}
    (hbudget : 2 * (gridErr + actualErr + balanceErr) ≤ R^(-q))
    (countCoverage : ∀ v, ‖v‖ = 1 →
      (∑ s ∈ Z.settings, |(∑ l, freqWeight P v s l) - Z.weight s v| * entryPrice s T) ≤ gridErr)
    (actual : ∀ v, ‖v‖ = 1 →
      |newActual Z v - ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T| ≤ actualErr)
    (input : ∀ v, ‖v‖ = 1 →
      |(∫ t, oldFlux O v t) + (∑ s ∈ Z.settings, Z.weight s v * entryPrice s T) +
        lastEnergy O v - inputEnergy A i h v| ≤ balanceErr)
    (scale : ∀ v, ‖v‖ = 1 → |lastEnergy O v * Real.sqrt (Real.log R) / R - 1| ≤ ε)
    (liveClock : ∀ v, ‖v‖ = 1 → ∀ y ∈ interior B.pair F i d,
      let u := E.V (QG.ScalarModel.BH.ordinary x (actualAt A i h (R^3*y) v))
      |(ev u E.ζ).re - lastEnergy O v| ≤ C*R^(-1/2:ℝ) ∧
        |(ev u E.η).re - lastEnergy O v| ≤ C/(R*Real.log R^2)) :
    lastSum P E O q ε d C := by
  intro v hv
  exact ⟨fun s _ => opening_initialHigh s _, (oldFlux_regular O v).1,
    terminalBalance_error ((gridSignal_error_le P v).trans (countCoverage v hv))
      (actual v hv) (input v hv) hbudget, scale v hv, liveClock v hv⟩

/-- The difference between the positive energy multiplier and the signed
normal diagonal on a positive frequency band. -/
theorem positiveFrequency_energy_difference {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    Real.sqrt (k*l) - (k+l)/2 = -(k-l)^2/(2*(Real.sqrt k+Real.sqrt l)^2) := by
  have hs : Real.sqrt k + Real.sqrt l ≠ 0 := (by positivity : 0 < Real.sqrt k + Real.sqrt l).ne'
  have hdiff : k-l = (Real.sqrt k-Real.sqrt l)*(Real.sqrt k+Real.sqrt l) := by
    nlinarith only [Real.sq_sqrt hk.le, Real.sq_sqrt hl.le]
  calc
    _ = -(Real.sqrt k - Real.sqrt l)^2 / 2 := by
      rw [Real.sqrt_mul hk.le]
      nlinarith only [Real.sq_sqrt hk.le, Real.sq_sqrt hl.le]
    _ = _ := by
      rw [hdiff, mul_pow, ← neg_mul, mul_div_mul_right _ _ (pow_ne_zero 2 hs)]

/-- The rank at the annular cutoff differs from the trace by at most
twice the trace defect. The input lists the eigenvalues on the finite
annular test space, including the value at the cutoff. -/
theorem annular_rank_trace_error {ι : Type*} (I : Finset ι) (eigen : ι → ℝ)
    (he : ∀ j ∈ I, eigen j ∈ Icc 0 1) :
    |((I.filter fun j => (1/2 : ℝ) ≤ eigen j).card : ℝ) - ∑ j ∈ I, eigen j| ≤
      2 * ∑ j ∈ I, (eigen j - eigen j ^ 2) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨h₀, h₁⟩ := he j hj
  by_cases hz : (1/2 : ℝ) ≤ eigen j
  · rw [ite_eq_left hz, abs_of_nonneg (sub_nonneg.mpr h₁)]
    nlinarith [mul_nonneg (show 0 ≤ 2 * eigen j - 1 by linarith) (sub_nonneg.mpr h₁)]
  · rw [ite_eq_right hz, zero_sub, abs_neg, abs_of_nonneg h₀]
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - 2 * eigen j by linarith)]


/-- A normalized annular rank estimate from the trace asymptotic and
the trace defect on the same finite annular space. -/
theorem annular_rank_estimate {ι : Type*} (I : Finset ι) (eigen : ι → ℝ)
    (he : ∀ j ∈ I, eigen j ∈ Icc 0 1) {K target traceErr defectErr : ℝ} (hK : 0 < K)
    (htrace : |(∑ j ∈ I, eigen j) / K^3 - target| ≤ traceErr)
    (hdefect : (∑ j ∈ I, (eigen j - eigen j ^ 2)) / K^3 ≤ defectErr) :
    |((I.filter fun j => (1/2 : ℝ) ≤ eigen j).card : ℝ) / K^3 - target| ≤
      traceErr + 2 * defectErr := by
  let rank : ℝ := (I.filter fun j => (1/2 : ℝ) ≤ eigen j).card
  let tr := ∑ j ∈ I, eigen j
  have hk : 0 < K^3 := pow_pos hK _
  have hdiff : |rank / K^3 - tr / K^3| ≤ 2 * defectErr := by
    rw [← sub_div, abs_div, abs_of_pos hk]
    have h₂ := (div_le_div_iff_of_pos_right hk).mpr (annular_rank_trace_error I eigen he)
    rw [mul_div_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left hdefect (by norm_num))
  calc
    |rank / K^3 - target| ≤ |rank / K^3 - tr / K^3| + |tr / K^3 - target| := abs_sub_le _ _ _
    _ ≤ traceErr + 2 * defectErr := by linarith [htrace]

end QG.Scalar.Evaporation
