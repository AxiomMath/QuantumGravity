import QG.Scalar.BlackHoles.Microscopic.Emission.MainPrefixDeviation
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform

/-! Rapid original-path deviations from a compact-interior physical flight. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassDrift MainMassTruncation MainMassFlight MainMassReference MainWordBlock
open private main_clippedContact_uniform from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightUniform

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The first-exit argument transfers the rapid bound to the whole original
path law. The radius retains the logarithmic absolute mass fluctuation. The constants
are uniform over the compact design and traversed subintervals. -/
theorem eventually_fineDeviationMass_le_rpow (F : Barrier) (modes : Finset ModeIndex)
    (ρ a xlo H K Y E margin p : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hxlo : 0 < xlo)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → a ≤ d.low → xlo ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      d.list ⊆ modes → ∀ (g : Gates F d) (n m : ℕ),
      IdleLaw.mass s m ≤ 2 * s.2.1 →
      ∀ {lo : ℝ} (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s m / s.2.1)),
        flight.eulerConstant ≤ E → d.x₀ + margin ≤ lo →
        (n : ℝ) * physicalStep s ≤ Y → (n : ℝ) * physicalStep s ≤ flight.duration →
        eventMass g n m (deviationEvent s n m (physicalSample flight) (C * MainMassAsymptotic.noise s.2.1)) ≤
          ENNReal.ofReal (s.2.1 ^ (-p)) := by
  obtain ⟨B, hB, D, hD, Mclip, hclip⟩ := main_clippedContact_uniform ρ a xlo H K hρ ha hxlo hH hK
  obtain ⟨S, hS⟩ := mainMassRate_uniform_lipschitz F modes ρ a H K xlo 2 hρ ha hH hK hxlo
  let C := Y * ((S : ℝ) + D + 22 + E) * Real.exp (Y * (S : ℝ)) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hlimit : Tendsto (fun M => C * MainMassAsymptotic.noise M) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul MainMassAsymptotic.noise_tendsto_zero
  let κ := 2 / (Y * B^2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 <|
    (eventually_ge_atTop (max 1 Mclip)).and <|
    (Real.tendsto_log_atTop.eventually_ge_atTop 1).and <|
    (hlimit.eventually (gt_mem_nhds hmargin)).and <|
    MainMassAsymptotic.failureBudget_eventually_le_rpow (Y := Y) hκ p
  refine ⟨M₀, C, hC, ?_⟩
  intro s hM₀' d hr hlow hx hhigh hcard hmodes g n m hentry lo flight hflight hlo hn hduration
  let M := s.2.1
  let L := length₂ s
  let step := physicalStep s
  let ε := M * L ^ 2
  let θ := MainMassAsymptotic.tilt Y B L M
  let bmean := (D * L / M^2 + 22 * Real.exp (-2 * L)) / M^2
  let η := 11 * Real.exp (-4 * L)
  let reference := physicalSample flight
  obtain ⟨hlarge, hlog, hsmall, hfail⟩ := hM₀ M hM₀'
  have hM : 0 < M := zero_lt_one.trans_le ((le_max_left _ _).trans hlarge)
  have hL₁ : 1 ≤ L := one_le_pow₀ hlog
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hs : 0 ≤ spacing s := div_nonneg (by positivity) (mul_nonneg hM.le hL.le)
  have hstep : 0 ≤ step := (physicalStep_pos hM hL).le
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hθ : 0 ≤ θ := (MainMassAsymptotic.tilt_pos hY hB hL hM).le
  have hbmean : 0 ≤ bmean := by dsimp [bmean]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hMs : Mclip ≤ M := (le_max_right _ _).trans hlarge
  have hstart : IdleLaw.mass s m / M ≤ 2 := (div_le_iff₀ hM).mpr hentry
  have hlo' : xlo ≤ lo := by linarith only [hlo, hx, hmargin]
  have hrate := hS d hM hL₁ hr hlow hhigh hcard hmodes
  have hmean (l : ℕ) (hl : main d l) :
      |-clippedMean g l M (B * L) / M^2 -
        step * (-mainMassRate d F (IdleLaw.mass s l / M))| ≤ bmean := by
    rw [mul_neg, physicalStep_mul_rate_eq_nominal g hM hL hl, ← neg_div, ← sub_div, abs_div,
      abs_of_nonneg (sq_nonneg M)]
    exact div_le_div_of_nonneg_right (hclip hMs d hr hlow hx hhigh hcard g l hl).2 (sq_nonneg M)
  have href (i : ℕ) (hi : i < n) :
      |reference (i+1) - reference i - step * (-mainMassRate d F (reference i))| ≤ E * step^2 := by
    have h := physical_euler_defect flight hM hL i
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hstep).trans hduration)
    simpa only [reference, step, mul_neg, sub_neg_eq_add] using
      h.trans (mul_le_mul_of_nonneg_right hflight (sq_nonneg _))
  have hlip (i : ℕ) (_ : i < n) (l : ℕ) (hl : main d l) :
      |(-mainMassRate d F (IdleLaw.mass s l / M)) - (-mainMassRate d F (reference i))| ≤
        (S : ℝ) * |IdleLaw.mass s l / M - reference i| := by
    have hmass : IdleLaw.mass s l / M ∈ Icc xlo 2 :=
      ⟨hx.trans ((le_div_iff₀ hM).mpr hl.1), (div_le_iff₀ hM).mpr hl.2⟩
    have hv := flight.position_mem ((i : ℝ) * step)
    have href' : reference i ∈ Icc xlo 2 := ⟨hlo'.trans hv.1, hv.2.trans hstart⟩
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using
      hrate.dist_le_mul _ hmass _ href'
  have hzero : reference 0 = IdleLaw.mass s m / M := by
    simp only [reference, RateBand.sample, Nat.cast_zero, zero_mul, flight.position_zero, M]
  have hlu : eulerError n step S (ε / M^2) (bmean + E * step^2)
      |IdleLaw.mass s m / M - reference 0| ≤ C * MainMassAsymptotic.noise M := by
    have hnorm : ε / M^2 = MainMassAsymptotic.noise M :=
      MainMassAsymptotic.normalized_threshold hM.ne'
    rw [hzero, sub_self, abs_zero, eulerError, zero_add, hnorm]
    exact MainMassAsymptotic.eulerBudget_le S.coe_nonneg hD.le hE hM hlog hn
  have hsmallMargin : d.x₀ + C * MainMassAsymptotic.noise M ≤ lo := by
    linarith only [hsmall,hlo]
  have hb := deviationMass_le g n m reference (fun x => -mainMassRate d F x) hs hM
    (show 0 ≤ B * L by positivity) S.coe_nonneg hε hbmean (show 0 ≤ E * step^2 by positivity)
    hθ hη hentry (fun l hl => (hclip hMs d hr hlow hx hhigh hcard g l hl).1)
    hmean href hlip hlu (fun i _ =>
      hsmallMargin.trans (flight.position_mem ((i : ℝ) * step)).1)
  have hopt := MainMassAsymptotic.optimized_exponential_le hY hB hL.le hM hn
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (n : ℝ) * η + 2 * Real.exp (-κ * L ^ 3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hopt (by norm_num))
    _ = MainMassAsymptotic.failureBudget κ M n := by
      unfold MainMassAsymptotic.failureBudget
      dsimp only [η, L, length₂, MainMassAsymptotic.contactLength, M]
      ring
    _ ≤ M ^ (-p) := hfail n hn

/-- The first-exit argument transfers the rapid bound to the whole original
path law. The constants are uniform over the stated compact design and
traversed subintervals, with a finite reference Euler constant bound. -/
theorem eventually_deviationMass_le_rpow (F : Barrier) (modes : Finset ModeIndex)
    (ρ a xlo H K Y E error p : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hxlo : 0 < xlo)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (herror : 0 < error) :
    ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → a ≤ d.low → xlo ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      d.list ⊆ modes → ∀ (g : Gates F d) (n m : ℕ),
      IdleLaw.mass s m ≤ 2 * s.2.1 →
      ∀ {lo : ℝ} (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s m / s.2.1)),
        flight.eulerConstant ≤ E → d.x₀ + error ≤ lo →
        (n : ℝ) * physicalStep s ≤ Y → (n : ℝ) * physicalStep s ≤ flight.duration →
        eventMass g n m (deviationEvent s n m (physicalSample flight) error) ≤
          ENNReal.ofReal (s.2.1 ^ (-p)) := by
  obtain ⟨M₀,C,_,hfine⟩ :=
    eventually_fineDeviationMass_le_rpow F modes ρ a xlo H K Y E error p hρ ha hxlo hH hK hY hE herror
  have hlimit : Tendsto (fun M => C * MainMassAsymptotic.noise M) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul MainMassAsymptotic.noise_tendsto_zero
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.1 (hlimit.eventually (gt_mem_nhds herror))
  refine ⟨max M₀ M₁,?_⟩
  intro s hM d hr hlow hx hhigh hcard hmodes g n m hentry lo flight hflight hlo hn hduration
  have hf := hfine ((le_max_left _ _).trans hM) d hr hlow hx hhigh hcard hmodes g n m hentry
    flight hflight hlo hn hduration
  refine (eventMass_le g n m (fun w _ hw => ?_)).trans hf
  obtain ⟨j,hj,hd⟩ := hw
  exact ⟨j,hj,((hM₁ s.2.1 ((le_max_right _ _).trans hM)).trans hd)⟩

/-- Charge failure of the incoming main margin to the rapid original
path deviation bound through the true terminal index. -/
theorem failedPrefixMass_le_of_flight (g : Gates F d) {k n m : ℕ}
    {H C xhi lo error : ℝ} (hM : 0 < s.2.1) (hs : 0 ≤ spacing s)
    (hentry : IdleLaw.mass s m ≤ 2 * s.2.1) (hxhi : IdleLaw.mass s m / s.2.1 ≤ xhi)
    (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s m / s.2.1))
    (hlo : d.x₀ + error + (n : ℝ) * (H * C * physicalStep s) ≤ lo) :
    failedPrefixMass g k m (MainBlockStart d H C xhi n) ≤
      eventMass g k m (deviationEvent s k m (physicalSample flight) error) :=
  (failedMainPrefixMass_le_flightDeviation g hM hs hentry hxhi flight hlo).trans
    (terminalDeviation_le g k m (physicalSample flight) error)

end QG.Scalar.Microscopic.MainPrefix
