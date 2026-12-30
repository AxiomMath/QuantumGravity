import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCutCenter

/-! The exact registered count stays in a slightly larger compact band. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening Live)
open scoped Classical NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation AutonomousMomentTransport
open MainMassReference MainMassFlight PhysicalThird PhysicalShiftedWindow
open PhysicalScoreCovariance PhysicalVarianceQuadrature PhysicalProjectedTransport

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- Extend the compact flight over the last block in the original
registered count. The extra band buys at least margin divided by the
upper rate, independently of how the age was rounded. -/
theorem full_visit_time (S : CompactDesign) (P : Opening B s) (R u y : ℝ)
    (hfit : CutFit S P R u y) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    (flight : RateBand (mainMassRate P.d F) (P.d.x₀ + S.margin)
      (IdleLaw.mass s P.initial / s.2.1))
    (hblock : (lastBlock s : ℝ) * physicalStep s ≤ min 1 (S.margin / flight.upper)) :
    (stepAt P R u y : ℝ) * physicalStep s ≤ S.maxTime + 1 ∧
      (stepAt P R u y : ℝ) * physicalStep s ≤ flight.duration := by
  let high := P.d.x₀ + 2 * S.margin
  let start := IdleLaw.mass s P.initial / s.2.1
  let limit := min S.maxTime (travelTime (mainMassRate P.d F) start high)
  let n := lastBlock s
  let t := stepAt P R u y
  have hhigh : high ∈ Icc (P.d.x₀ + S.margin) start :=
    ⟨by dsimp only [high]; linarith only [S.margin_pos], hfit.entryMargin⟩
  have hlimit : 0 ≤ limit := le_min S.maxTime_pos.le (flight.travelTime_mem hhigh).1
  have hperiod : 0 < period P.d := by
    have heps : 0 < P.d.ε := P.d.allowed.2.2.2.2.2.1.1
    unfold period
    positivity
  obtain ⟨hnt, hprefix⟩ := (stepAt_prefix_iff P R u y limit n hperiod
    (physicalStep_pos hM hL) hlimit).mpr ⟨hfit.ageLower, hfit.ageUpper⟩
  have hprefix' := le_min_iff.mp hprefix
  have hblocks := le_min_iff.mp hblock
  have hsplit : (t : ℝ) * physicalStep s =
      ((t - n : ℕ) : ℝ) * physicalStep s + (n : ℝ) * physicalStep s := by
    rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hnt]
  have hgap := (flight.travelTime_diff_bounds ⟨le_rfl, flight.ordered⟩ hhigh hhigh.1).1
  change (high - (P.d.x₀ + S.margin)) / flight.upper ≤
    flight.duration - travelTime (mainMassRate P.d F) start high at hgap
  rw [show high - (P.d.x₀ + S.margin) = S.margin by dsimp only [high]; ring] at hgap
  change (t : ℝ) * physicalStep s ≤ S.maxTime + 1 ∧ (t : ℝ) * physicalStep s ≤ flight.duration
  rw [hsplit]
  exact ⟨add_le_add hprefix'.1 hblocks.1,
    (add_le_add hprefix'.2 hblocks.2).trans (by linarith only [hgap])⟩

private theorem lastBlock_time_le_noise (s : IdleLaw.Setting)
    (hM : 1 ≤ s.2.1) (hL : 1 ≤ length₂ s) :
    (lastBlock s : ℝ) * physicalStep s ≤ MainMassAsymptotic.noise s.2.1 := by
  have hM₀ := zero_lt_one.trans_le hM
  have hfloor : (lastBlock s : ℝ) ≤ s.2.1 := calc
    _ ≤ s.2.1 ^ (4 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hM₀.le _)
    _ ≤ s.2.1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    _ = _ := Real.rpow_one _
  calc
    _ ≤ s.2.1 * physicalStep s :=
      mul_le_mul_of_nonneg_right hfloor (physicalStep_pos hM₀ (zero_lt_one.trans_le hL)).le
    _ = length₂ s / s.2.1 := by unfold physicalStep; field_simp [hM₀.ne']
    _ ≤ MainMassAsymptotic.noise s.2.1 := by
      change length₂ s / s.2.1 ≤ length₂ s ^ 2 / s.2.1
      exact div_le_div_of_nonneg_right (le_self_pow₀ hL (by decide)) hM₀.le

/-- A buffered rounded visit has a complete fitted comparison on the
same original `Opening`. The geometric bounds, calendar, mass and
entropy flight and discrete rows use one selected design. -/
theorem exists_fittedVisit (S : CompactDesign) (F : Barrier) :
    ∃ Mmin E Dcap : ℝ, 0 ≤ E ∧ 0 ≤ Dcap ∧
      ∀ {s : IdleLaw.Setting} {B : QG.Canonical.BH.System v f J F}
        (P : Opening B s) (R u y : ℝ),
        Mmin ≤ s.2.1 → IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
        CutFit S P R u y → ∀ domain : StationaryDomain P.d,
        ∃ (hinit : P.initial ∈ stationaryUsed P.d) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
          (hlo : 0 < P.d.x₀ + S.margin)
          (flight : RateBand (mainMassRate P.d F) (P.d.x₀ + S.margin)
            (IdleLaw.mass s P.initial / s.2.1)),
          let center := visitCenter P flight (stepAt P R u y)
          let W := visitCut P R u y center domain hinit hM hL hlo flight
          FlightFit W S.modes S.rateLower S.rateUpper S.frequencyLower S.frequencyUpper
            S.xLower S.modeCount (S.maxTime + 1) E S.margin Dcap ∧
          InstalledMassFlow W ∧ InstalledEntropyReference W ∧ InstalledDerivative W ∧
          W.covariance = mainCovariance P.d F ∧ W.drift = physicalDrift P.d F ∧
          cutoffCenterError W = 0 := by
  obtain ⟨lower, upper, lip, hLower, hUpper, hband⟩ :=
    uniformRateBand F S.modes S.rateLower S.frequencyLower S.frequencyUpper S.modeCount
      S.bandwidth S.xLower 2 S.rateLower_pos S.frequencyLower_pos
      (S.frequencyLower_pos.trans_le S.frequency_order) S.modeCount_nonneg
      S.bandwidth_pos S.xLower_pos S.xLower_le
  let E := (lip : ℝ) * upper ^ 2 / lower
  have hE : 0 ≤ E := div_nonneg (mul_nonneg lip.coe_nonneg (sq_nonneg _)) hLower.le
  obtain ⟨G, hG, hD⟩ := physicalDrift_uniform F S.modes S.rateLower S.rateUpper
    S.frequencyLower S.frequencyUpper S.xLower S.modeCount S.rateLower_pos
    S.frequencyLower_pos S.xLower_pos (S.frequencyLower_pos.le.trans S.frequency_order)
    S.modeCount_nonneg
  obtain ⟨Mlog, hMlog⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
    (max 1 (2 * (2 * Real.pi) / S.bandwidth)))
  have hUpper₁ : 0 < upper + 1 := by positivity
  obtain ⟨Mnoise, hMnoise⟩ := eventually_atTop.mp
    (MainMassAsymptotic.noise_tendsto_zero.eventually_le_const
      (lt_min zero_lt_one (div_pos S.margin_pos hUpper₁)))
  refine ⟨max 1 (max Mlog Mnoise), E, G, hE, hG, ?_⟩
  intro s B P R u y hmin hentry hfit domain
  have hM₁ : 1 ≤ s.2.1 := (le_max_left _ _).trans hmin
  have hM := zero_lt_one.trans_le hM₁
  have hlog := hMlog s.2.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hmin))
  have hlog₁ : 1 ≤ Real.log s.2.1 := (le_max_left _ _).trans hlog
  have hL₁ : 1 ≤ length₂ s := one_le_pow₀ hlog₁
  have hL := zero_lt_one.trans_le hL₁
  have hgrid : 2 * (2 * Real.pi / length₂ s) ≤ S.bandwidth := by
    have h := (div_le_iff₀ S.bandwidth_pos).mp ((le_max_right _ _).trans hlog)
    have hlogL : Real.log s.2.1 ≤ length₂ s := le_self_pow₀ hlog₁ (by decide)
    rw [← mul_div_assoc, div_le_iff₀ hL]
    exact h.trans (by rw [mul_comm S.bandwidth]; exact
      mul_le_mul_of_nonneg_right hlogL S.bandwidth_pos.le)
  have hlo' : S.xLower ≤ P.d.x₀ + S.margin :=
    hfit.x₀.trans (le_add_of_nonneg_right S.margin_pos.le)
  have hlo := S.xLower_pos.trans_le hlo'
  have horder : P.d.x₀ + S.margin ≤ IdleLaw.mass s P.initial / s.2.1 := by
    have hh := hfit.entryMargin
    linarith only [hh, S.margin_pos]
  have hstart : IdleLaw.mass s P.initial / s.2.1 ≤ 2 := (div_le_iff₀ hM).mpr hentry
  obtain ⟨flight, hlower, hupper, hlip⟩ := hband P.d hM hL₁ hfit.rateLower hfit.low hfit.high
    hfit.modeCount hfit.modes hfit.bandwidth hgrid hlo' horder hstart
  have hbandE : flight.eulerConstant ≤ E := by
    unfold RateBand.eulerConstant E
    rw [hlower, hupper, hlip]
  have hblock := (lastBlock_time_le_noise s hM₁ hL₁).trans
    (hMnoise s.2.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hmin)))
  have hupperPos : 0 < flight.upper := flight.lower_pos.trans_le
    ((flight.bounds _ ⟨flight.ordered, le_rfl⟩).1.trans (flight.bounds _ ⟨flight.ordered, le_rfl⟩).2)
  have hblock' : (lastBlock s : ℝ) * physicalStep s ≤ min 1 (S.margin / flight.upper) :=
    hblock.trans (min_le_min le_rfl (div_le_div_of_nonneg_left S.margin_pos.le hupperPos
      (by rw [hupper]; exact le_add_of_nonneg_right zero_le_one)))
  obtain ⟨horizon, htime⟩ := full_visit_time S P R u y hfit hM hL flight hblock'
  have hmain : main P.d P.initial := by
    exact ⟨(le_div_iff₀ hM).mp ((le_add_of_nonneg_right S.margin_pos.le).trans horder), hentry⟩
  have hinit : P.initial ∈ stationaryUsed P.d := Or.inr (Or.inl hmain)
  let center := visitCenter P flight (stepAt P R u y)
  let W := visitCut P R u y center domain hinit hM hL hlo flight
  have hw : FlightFit W S.modes S.rateLower S.rateUpper S.frequencyLower S.frequencyUpper
      S.xLower S.modeCount (S.maxTime + 1) E S.margin G := by
    refine ⟨rfl, rfl, hfit.rateLower, hfit.rateUpper, hfit.low, hfit.high, hfit.x₀,
      hfit.modes, hfit.modeCount, hentry, horizon, ?_, ⟨_, flight, hbandE, le_rfl, htime, ?_⟩⟩
    · intro j _ i
      have hj := flight.position_mem ((j : ℝ) * physicalStep s)
      have hj' : physicalSample flight j ∈ Icc S.xLower 2 :=
        ⟨hlo'.trans hj.1, hj.2.trans hstart⟩
      exact ((hD P.d hM hL₁ hfit.rateLower hfit.rateUpper hfit.low hfit.high
        hfit.modeCount hfit.modes).1 _ hj' i).2.1
    · exact fun _ _ => rfl
  obtain ⟨hflow, hentropy, hderiv⟩ := visitCut_installed P R u y center domain hinit hM hL hlo flight htime
  refine ⟨hinit, hM, hL, hlo, flight, hw, hflow, hentropy, hderiv, rfl, rfl, ?_⟩
  exact (visitCut_centerError P R u y center domain hinit hM hL hlo flight).trans
    (by change |center - center| = 0; rw [sub_self, abs_zero])

end QG.Scalar.Microscopic.PhysicalCutCenter
