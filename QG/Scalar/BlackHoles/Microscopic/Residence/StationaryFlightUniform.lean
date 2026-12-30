import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassAsymptotic
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFlightSurvival
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUniformDebit

/-! A uniform reference-flight cutoff for the original stationary
survivor trace on the literal retained path tree. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open MainMassDrift MainMassTruncation MainMassReference MainMassFlight
open private installed from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace

private theorem main_clippedContact_uniform (ρ a x₀ H K : ℝ)
    (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ B > (0 : ℝ), ∃ D > (0 : ℝ), ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 →
      ∀ (d : Mesh s), ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
      ∀ {F : Barrier} (g : Gates F d) (m : ℕ), main d m →
      let M := s.2.1
      let L := length₂ s
      let cutoff := B * L
      upperDebitProbability g m M cutoff ≤ ENNReal.ofReal (11 * Real.exp (-4 * L)) ∧
        |-clippedMean g m M cutoff - (-productMean g m M (2 * d.rate * IdleLaw.mass s m))| ≤
          D * L / M ^ 2 + 22 * Real.exp (-2 * L) := by
  obtain ⟨B, hB, Mclip, hclip⟩ := main_clippedDebit_uniform ρ a x₀ H K hρ ha hx₀ hH hK
  obtain ⟨D, hD, Mdrift, hdrift⟩ := main_actualMean_productMean_uniform ρ a x₀ H K hρ ha hx₀ hH hK
  refine ⟨B, hB, D, hD, max Mclip Mdrift, fun {s} hs d hrate hlo hmass hhi hcard {F} g m hmain => ?_⟩
  obtain ⟨hprob, _, _, hloss₀, hloss, hexact⟩ :=
    hclip ((le_max_left _ _).trans hs) d hrate hlo hmass hhi hcard g m hmain
  have h := hdrift ((le_max_right _ _).trans hs) d hrate hlo hmass hhi hcard g m hmain
  refine ⟨hprob, ?_⟩
  rw [show -clippedMean g m s.2.1 (B * length₂ s) - (-productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m)) =
    -(actualMean g m s.2.1 - productMean g m s.2.1 (2 * d.rate * IdleLaw.mass s m)) +
      lostDebitMean g m s.2.1 (B * length₂ s) by linarith only [hexact]]
  exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg hloss₀]; exact add_le_add h hloss)

private theorem physicalStep_tendsto_zero : Tendsto MainMassAsymptotic.step atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 2 (by norm_num)).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  change (Real.log M) ^ (2 : ℝ) * Real.exp (-(2 : ℝ) * Real.log M) =
    MainMassAsymptotic.step M
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log hM]
  rfl

private theorem cutoff_le_root {s : IdleLaw.Setting} {d : Mesh s} {n N : ℕ}
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hn : main d n)
    {Y x₀ : ℝ} (hx : x₀ ≤ d.x₀)
    (horizon : (N : ℝ) * physicalStep s ≤ Y)
    (hbudget : 2 * Real.pi * Y ≤ x₀ * (length₂ s)^2) : N ≤ n := by
  have hr : x₀ ≤ IdleLaw.mass s n / s.2.1 :=
    hx.trans ((le_div_iff₀ hM).mpr hn.1)
  have he : (n : ℝ) * physicalStep s =
      (IdleLaw.mass s n / s.2.1) * ((length₂ s)^2 / (2 * Real.pi)) := by
    unfold physicalStep IdleLaw.mass spacing
    field_simp [hM.ne', hL.ne', Real.pi_ne_zero]
  have hY : Y ≤ (n : ℝ) * physicalStep s := calc
    _ ≤ x₀ * ((length₂ s)^2 / (2 * Real.pi)) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hbudget)
    _ ≤ _ := he ▸ mul_le_mul_of_nonneg_right hr (by positivity)
  exact Nat.cast_le.mp (le_of_mul_le_mul_right (horizon.trans hY) (physicalStep_pos hM hL))

/-- On the original main and sparse lists the actual Haar survivor has
rapid mean at a visit within any fixed normalized tolerance of the
reciprocal main flight plus the squared sparse threshold allowance.
The integer visit lies within the deterministic descent budget.
All mass cutoffs and the sparse-rate constant are uniform in the
rounded entrance and stationary contact satisfying the displayed design. -/
theorem exists_referenceFlightSurvival_uniform
    (F : Barrier) (modes : Finset ModeIndex)
    (ρ a x₀ H K w δ : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀) (hx₂ : x₀ ≤ 1/2)
    (hH : 0 < H) (hK : 0 ≤ K) (hw : 0 < w) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ M₀ debit decay : ℝ, 0 < debit ∧ 0 < decay ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        d.list ⊆ modes → w ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
        ∀ {initial : ℕ} (A : Allocation d) (root : UpperLevel (d := d) initial)
          (G : StationaryContactData d) (E : ExteriorFallbackMargins d),
          main d root.val →
          ∃ N : ℕ, N + 1 ≤ root.val ∧
            (∫ U, (survivalEffect A root (F := F) G E (N+1) U).trace.re / (dimension d root.val : ℝ)
              ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤ Real.exp (-decay * length₂ s) ∧
            ((N+1 : ℕ) : ℝ) * physicalStep s ≤
              travelTime (mainMassRate d F) (IdleLaw.mass s root.val / s.2.1) d.x₀ +
                d.x₀^2 / debit + δ := by
  obtain ⟨C₀, hdebit⟩ := stationarySmallDebit_uniform_largeMass ρ a x₀ H K w hρ ha hx₀ hH.le hK hw
  obtain ⟨B, hB, D, hD, Mclip, hclip⟩ := main_clippedContact_uniform ρ a x₀ H K hρ ha hx₀ hH.le hK
  let lo := x₀ / 2
  have hlo : 0 < lo := half_pos hx₀
  have hlo₂ : lo ≤ 2 := by dsimp [lo]; linarith only [hx₂]
  obtain ⟨lower, upper, lip, hlower, hu₀, hband⟩ :=
    uniformRateBand F modes ρ a H K w lo 2 hρ ha hH hK hw hlo hlo₂
  let slack := min (x₀ / 4) (δ * lower / 2)
  have hslack : 0 < slack := lt_min (by positivity) (by positivity)
  have hslack₁ : slack ≤ x₀ / 4 := min_le_left _ _
  have hslack₂ : slack / lower ≤ δ / 2 := by
    apply (div_le_iff₀ hlower).mpr
    calc
      slack ≤ δ * lower / 2 := min_le_right _ _
      _ = δ / 2 * lower := by ring
  let Y := 2 / lower + 1
  have hY : 0 < Y := by dsimp [Y]; positivity
  let κ := 2 / (Y * B^2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let euler := (lip : ℝ) * upper^2 / lower
  have heuler : 0 ≤ euler := by dsimp [euler]; positivity
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨Mtail, debit, hd, htail⟩ := hdebit Cmax hCmax
  let Ylow := 1 / debit + 2
  let Z := Y + Ylow
  let γ := min 4 (min κ debit)
  have hγ : 0 < γ := lt_min (by norm_num) (lt_min hκ hd)
  have hγ₄ : γ ≤ 4 := min_le_left _ _
  have hγκ : γ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hγd : γ ≤ debit := (min_le_right _ _).trans (min_le_right _ _)
  let decay := γ / 2
  let C := 11 * Y + 2 + Ylow
  have hgeom : ∀ᶠ M : ℝ in atTop,
      max 1 (max (4 * Real.pi / w) (max (2 * Real.pi * Z / x₀) (6 / γ))) ≤ Real.log M :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have hstep : ∀ᶠ M : ℝ in atTop,
      MainMassAsymptotic.step M < min 1 (min (x₀ / (4 * (1 + upper))) (δ / 6)) :=
    physicalStep_tendsto_zero.eventually (gt_mem_nhds
      (lt_min zero_lt_one (lt_min (by positivity) (by positivity))))
  have hEuler := MainMassAsymptotic.eulerBudget_eventually_lt (Y := Y)
    lip.coe_nonneg hD.le heuler hslack
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (max C (max 2 (max Mclip Mtail)))).and
      (hgeom.and (hstep.and hEuler)))
  refine ⟨M₀, debit, decay, hd, half_pos hγ, ?_⟩
  intro s hs d hr ha' hx hdHi hcard hmodes hwidth hC₀ hCm initial A root G E hroot
  let M := s.2.1
  let L := length₂ s
  let step := physicalStep s
  let start := IdleLaw.mass s root.val / M
  let target := d.x₀ - slack
  let N := physicalHitIndex d F start target
  let J := sparseVisitAfterMain d debit
  obtain ⟨hlarge, hlg, hstepM, hEu⟩ := hM₀ M hs
  have hmax := (le_max_right _ _).trans hlarge
  have hM₂ : 2 ≤ M := (le_max_left _ _).trans hmax
  have hM : 0 < M := (by norm_num : (0 : ℝ) < 2).trans_le hM₂
  have hl₁ : 1 ≤ Real.log M := (le_max_left _ _).trans hlg
  have hL₁ : 1 ≤ L := one_le_pow₀ hl₁
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hsm : 0 < spacing s := div_pos (by positivity) (mul_pos hM hL)
  have hst := physicalStep_pos hM hL
  have hstep₁ : step ≤ 1 := hstepM.le.trans (min_le_left _ _)
  have hstepδ : step ≤ δ / 6 := hstepM.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLlog : Real.log M ≤ L := le_self_pow₀ hl₁ (by decide)
  have hbin : 2 * (2 * Real.pi / L) ≤ w := by
    have hwidth' : 4 * Real.pi / w ≤ L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans hlg)).trans hLlog
    have hmul := (div_le_iff₀ hw).mp hwidth'
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hL).mpr
    linarith only [hmul]
  have hstart : d.x₀ ≤ start := (le_div_iff₀ hM).mpr hroot.1
  have hstart₂ : start ≤ 2 := (div_le_iff₀ hM).mpr hroot.2
  have htarget₀ : lo ≤ target := by dsimp [lo, target]; linarith only [hx, hslack₁, hx₀]
  have htargetStart : target ≤ start := (sub_le_self _ hslack.le).trans hstart
  have htarget : target ∈ Icc lo start := ⟨htarget₀, htargetStart⟩
  obtain ⟨flight, hfLower, hfUpper, hfLip⟩ :=
    hband d hM hL₁ hr ha' hdHi hcard hmodes hwidth hbin le_rfl (htarget₀.trans htargetStart) hstart₂
  obtain ⟨global, _, _, hgLip⟩ :=
    hband d hM hL₁ hr ha' hdHi hcard hmodes hwidth hbin le_rfl hlo₂ (le_rfl : (2 : ℝ) ≤ 2)
  have hlip : LipschitzOnWith lip (mainMassRate d F) (Icc lo 2) := hgLip ▸ global.lipschitz
  have hU : 0 < upper := by
    rw [← hfUpper]
    exact flight.lower_pos.trans_le ((flight.bounds start ⟨flight.ordered, le_rfl⟩).1.trans
      (flight.bounds start ⟨flight.ordered, le_rfl⟩).2)
  have hFull : step ≤ (target - lo) / flight.upper := by
    rw [hfUpper]
    have hsmall : step ≤ x₀ / (4 * (1 + upper)) :=
      hstepM.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hquarter : x₀ / 4 ≤ target - lo := by dsimp [target, lo]; linarith only [hx, hslack₁]
    exact hsmall.trans ((by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_left (by positivity) hU (le_add_of_nonneg_left zero_le_one) :
        x₀ / (4 * (1 + upper)) ≤ (x₀ / 4) / upper).trans
      (div_le_div_of_nonneg_right hquarter hU.le))
  have htime := (physical_hit_time_bounds flight hM hL htarget).2
  have htargetPos : 0 ≤ target := hlo.le.trans htarget₀
  have htravelBound := (flight.travelTime_diff_bounds htarget ⟨flight.ordered, le_rfl⟩ htargetStart).2
  rw [show travelTime (mainMassRate d F) start start = 0 by simp [travelTime],
    sub_zero, hfLower] at htravelBound
  have htravel : travelTime (mainMassRate d F) start target ≤ 2 / lower :=
    htravelBound.trans (div_le_div_of_nonneg_right (by linarith only [hstart₂, htargetPos]) hlower.le)
  have hN : (N : ℝ) * step ≤ Y := by
    change (N : ℝ) * step < travelTime (mainMassRate d F) start target + step at htime
    dsimp only [Y]
    linarith only [htime, htravel, hstep₁]
  have dx : d.x₀ ∈ Ioo 0 (1/2) := d.allowed.2.2.2.1
  have hxSq : d.x₀^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ dx.1.le (dx.2.le.trans (by norm_num : (1/2 : ℝ) ≤ 1)) 2
  have htailTime := (sparseVisitAfterMain_bounds d hM hL hd).2
  have hJ : (J : ℝ) * step ≤ Ylow := by
    change (J : ℝ) * step ≤ d.x₀^2 / debit + 2 * step at htailTime
    have hsparse := div_le_div_of_nonneg_right hxSq hd.le
    dsimp only [Ylow]
    linarith only [htailTime, hsparse, hstep₁]
  let g := installed A (F := F) (identityData (initial := initial) G) E
  have hclipMass : Mclip ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have htailMass : Mtail ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hmax)
  have heu := hEu N hN
  rw [MainMassAsymptotic.eulerBudget, ← MainMassAsymptotic.normalized_threshold hM.ne'] at heu
  have hef : flight.eulerConstant = euler := by
    rw [RateBand.eulerConstant, hfLip, hfUpper, hfLower]
  have hbounded := survival_at_reference_flight A root (F := F) G E hM hL hsm.le
    flight hlip hroot hslack htarget₀ hFull hB.le
    (show 0 ≤ D * L / M ^ 2 + 22 * Real.exp (-2 * L) by positivity)
    (show 0 < M * L ^ 2 by positivity) (MainMassAsymptotic.tilt_pos hY hB hL hM).le
    (show 0 ≤ 11 * Real.exp (-4 * L) by positivity) (Real.exp_nonneg _) hd
    (fun m hm => (hclip hclipMass d hr ha' hx hdHi hcard g m hm).1)
    (fun m hm => (hclip hclipMass d hr ha' hx hdHi hcard g m hm).2)
    (fun m hm => htail htailMass d hr ha' hx hdHi hcard hwidth hC₀ hCm g m (Or.inr hm))
    (by rw [hef]; exact heu)
  have hopt := MainMassAsymptotic.optimized_exponential_le hY hB hL.le hM hN
  have count_le {k : ℕ} {T : ℝ} (hk : (k : ℝ) * step ≤ T) : (k : ℝ) ≤ T * M^2 := by
    have ht : (k : ℝ) * L ≤ T * M^2 :=
      (div_le_iff₀ (sq_pos_of_pos hM)).mp (by simpa only [step, physicalStep, mul_div_assoc] using hk)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hL₁).trans ht
  let θ := MainMassAsymptotic.tilt Y B L M
  let e := Real.exp (-γ * L)
  have hclipping : Real.exp (-4 * L) ≤ e := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hγ₄ hL.le)
  have hcentering : Real.exp (N * ((B * L / 2)^2 * θ^2 / 2) - θ * (M * L^2)) ≤ e := by
    refine hopt.trans (Real.exp_le_exp.mpr ?_)
    simpa only [neg_mul] using neg_le_neg ((mul_le_mul_of_nonneg_right hγκ hL.le).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hL₁ (show (3 : ℕ) ≠ 0 by decide)) hκ.le))
  have hsparse : Real.exp (-debit * L) ≤ e := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hγd hL.le)
  have hcounts : (N : ℝ) * 11 + 2 + J ≤ C * M^2 := by
    have hn := mul_le_mul_of_nonneg_right (count_le hN) (show (0 : ℝ) ≤ 11 by norm_num)
    have hj := count_le hJ
    have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (show 1 ≤ M by linarith only [hM₂]) :
      1 ≤ M^2) (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp only [C]
    nlinarith only [hn, hj, h₂]
  have hExp : M^3 * e ≤ Real.exp (-decay * L) := by
    have hglog : 6 / γ ≤ Real.log M :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlg))
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hglog) (zero_le_one.trans hl₁)
    rw [← Real.exp_log hM, ← Real.exp_nat_mul]
    change Real.exp (3 * Real.log M) * Real.exp (-γ * L) ≤ Real.exp (-decay * L)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [decay, L, length₂]
    nlinarith only [hmul]
  have hcost : (∫ U, (survivalEffect A root (F := F) G E (N + J) U).trace.re /
        (dimension d root.val : ℝ) ∂mixerTupleHaar (LevelDimension (d := d) (initial := initial))) ≤
        Real.exp (-decay * L) := calc
    _ ≤ ((N : ℝ) * 11 + 2 + J) * e := by
      apply hbounded.1.trans
      change (N : ℝ) * (11 * Real.exp (-4 * L)) +
          2 * Real.exp (N * ((B * L / 2)^2 * θ^2 / 2) - θ * (M * L^2)) +
          (J : ℝ) * Real.exp (-debit * L) ≤ _
      rw [add_mul, add_mul, mul_assoc]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hclipping (by norm_num)) (Nat.cast_nonneg N))
        (mul_le_mul_of_nonneg_left hcentering (by norm_num)))
        (mul_le_mul_of_nonneg_left hsparse (Nat.cast_nonneg _))
    _ ≤ M^3 * e := mul_le_mul_of_nonneg_right (hcounts.trans
      ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlarge) (sq_nonneg M)).trans_eq
        (by ring))) (Real.exp_nonneg _)
    _ ≤ _ := hExp
  have hNJ : ((N+J : ℕ) : ℝ) * step ≤ Z := by
    push_cast
    rw [add_mul]
    exact add_le_add hN hJ
  have hBudget : 2 * Real.pi * Z ≤ x₀ * L^2 := by
    have hlog : 2 * Real.pi * Z / x₀ ≤ L^2 :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hlg)).trans
        (hLlog.trans (le_self_pow₀ hL₁ (by decide)))
    simpa only [mul_comm] using (div_le_iff₀ hx₀).mp hlog
  have hshort := cutoff_le_root hM hL hroot hx hNJ hBudget
  have hjpos : 0 < J := Nat.zero_lt_succ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show N + J ≠ 0 by omega)
  change N + J = n + 1 at hn
  refine ⟨n, by rw [← hn]; exact hshort, ?_, ?_⟩
  · rw [← hn]
    exact hcost
  · rw [← hn]
    have hbound := hbounded.2
    change ((N + J : ℕ) : ℝ) * step ≤
      travelTime (mainMassRate d F) start d.x₀ + slack / flight.lower + d.x₀^2 / debit + 3 * step at hbound
    rw [hfLower] at hbound
    change ((N + J : ℕ) : ℝ) * step ≤ travelTime (mainMassRate d F) start d.x₀ + d.x₀^2 / debit + δ
    linarith only [hbound, hslack₂, hstepδ]

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
