import QG.Scalar.Integration.LocalTests.RegisteredCommonWindows
import QG.Scalar.Integration.Experiments.RegisteredMeetingPrices
import QG.Scalar.Integration.Experiments.RegisteredPaidEntry
import QG.Scalar.Integration.Experiments.RegisteredTableBounds
import QG.Scalar.Integration.Experiments.RegisteredUniformReadings
import QG.Scalar.Integration.LocalTests.RegisteredWordUltrasoft

/-! Choose the two signed physical readings on one localized table.
The collision, trial scale, shell series and window prices precede
the delay profiles. The clock floor precedes the positions and the
fitted reference frame. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Witness Fields Scattering
open Scattering.ParticleCalibration
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredContinuation RegisteredNearby
open RegisteredPaidEntry (PaidEntrance exists_stagePrice)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- Both hit tests hold for all larger distances, with the same
conversion windows at every choice of the earlier polygon floor. -/
def ClockWords {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    (motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c) (shell : ℕ → Op completedHilbert)
    {J : ℝ} {a : Canonical.BH.Pair J} {I : ScheduleInputs}
    {extra : StageSchedule I → ScheduleInputs}
    (clock : RegisteredClockStarts a I extra) (N : ℕ) : Prop :=
  ∀ᶠ first : ℕ in atTop, N ≤ first ∧
    (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ S.design.windows.stage (r j)) ∧
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (ε : ℕ → ℝ), (∀ j, 0 < ε j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
    (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (ε j) ∧
      Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
        (modes j) (dim j) (r j) (ε j) ∧
      NewtonPositionTransfer c j (nearTest c S.design.g d j) (w j)) ∧
    ∃ W : PhysicalWord S Y motion (clock.schedule N) first d d' shell,
      Ultrasoft (outerWord W.U₀ W.Ug W.Sa W.Ss W.R) ∧
      ∀ l ≤ first, W.Windows (clock.schedule l)

/-- One fitted collision before all delay profiles, one trial before
both signed words, and one floor for the table, transitions, two prices,
conversions and readings. The last universal arguments permit choosing
the physical stage tests after the private schedule and both prices.
Evaluate the extra cost after selecting a and b, before choosing W. -/
theorem paid_clock_at (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths : ℕ → ℝ)
    (cost : ℝ → (ℕ → ℕ) → ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (highFloor floor : ℝ)
    {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon) :
    ∃ price : ℕ → ℝ, (∀ j, 1 ≤ price j) ∧ PaidEntrance c ℓ hℓ price ∧
    ∃ A : CollisionData, A.χ = Scattering.step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < cap ∧
    ∃ T < T₀, ∃ collision : SmoothMixedCollision c A T,
      OrderedChargeEquation c (adjusted A collision.adjustment) ∧
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
      (∀ᶠ j in atTop, b j ≤ j ∧
        ∀ i ≤ b j, |tariff (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
    ∃ (n : ℕ) (cube : WickVertexCubeFamily n) (shell : ℕ → Op completedHilbert),
      (∀ᶠ k in atTop, SlowPhysical cube c (lateShear c).cut k (shell k)) ∧
    ∀ᶠ visible : ℕ in atTop, ∃ E₀ > (0 : ℝ), ∀ start ≥ E₀,
      (∀ e ≥ start, c.mass * r visible / 2 < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) ∧
    ∃ (W : Canonical.RadialDelay.Windows) (power : ℕ) (a : ℝ),
      a ∈ Ioc (0 : ℝ) (min aCap 1) ∧ W.δ = δ ∧ W.fastStart = fast ∧
      highFloor < W.high ∧ (2:ℝ)^(layer+1) ≤ W.high ∧ TrialOnsets W ∧
      (∀ t ≥ (2:ℝ)^power, (W.stage t : ℝ) ≤ 1 + Real.log (1+t)) ∧
      WindowTests E (einsteinEnergyStageCost c price (cost a b)) W power ∧
      WindowTests E (newtonWickCost c a (fun j => b j) widths) W power ∧
    ∀ᶠ j₀ : ℕ in atTop, W.stage (2^power) < j₀ ∧
    ∃ (Z₀ : RegisteredSplitting.Choice c cube 25 η j₀ W)
      (motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c) (Y₀ : NewtonRows Z₀ visible start δ a),
      QG.Scalar.Laboratory.NewtonLocalRotation Z₀ motion ∧ QG.Scalar.Laboratory.NewtonRaySum Z₀ (Y₀.A false) ∧
    ∃ α ∈ Ioo (1/3 : ℝ) (2/3), ∀ d R : ℕ → ℝ,
      (∀ j : ℕ, d j ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(j : ℝ)))) →
      (∀ j : ℕ, (2 : ℝ)^(4*j) ≤ R j) →
    ∃ S : RadialRegistration.Selection c (adjusted A collision.adjustment),
      S.mesh.B < massFloor ∧ S.mesh.B < S.design.windows.high ∧ S.mesh.ε = ε ∧
      S.design.windows = W ∧ S.design.d = d ∧ S.design.D = R ∧
      S.blocks.a = a ∧ S.blocks.trialPower = power ∧ floor < S.blocks.Eres ∧
      16 ≤ S.blocks.Eres ∧ 16/a ≤ S.blocks.Eres ∧
      S.fit.region.carrierStart = start ∧ PhysicalFittedMatch S.fit α ∧ FittedCountBound S.fit ∧
      FittedFieldAction S.fit ∧
      (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ))) ∧
    ∃ (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
      (trial : ChosenTrial S.fit completedSectors b widths C),
      HEq Z Z₀ ∧ HEq Y Y₀ ∧ QG.Scalar.Laboratory.NewtonLocalRotation Z motion ∧
    ∀ {τ : ℝ}, τ ∈ Ioc (0:ℝ) (1/2048) →
    ∀ sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ,
    ∃ K ≥ (17 : ℝ), ∃ Khead ≥ (1 : ℝ),
    ∀ (pair : Canonical.BH.Pair (Barriers.threshold c (D.e.bound * D.e.small)))
      (I : ScheduleInputs) (extra : StageSchedule I → ScheduleInputs)
      (menu : ℕ → Finset Wave) (prompt : ℕ),
    ∃ clock : RegisteredClockStarts pair I
        (fun t => ((extra t).afterWindows S.design.windows S.blocks.trialPower).withPrompt menu),
    ∀ᶠ N : ℕ in atTop, prompt ≤ N ∧ QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
      Nonempty (RegisteredFractionInstallation pair (clock.schedule N)) ∧
      clock.MeetingPrices c E price (cost S.blocks.a b)
        (newtonWickCost c S.blocks.a (fun j => b j) widths) N ∧
      BeforeFrames D collision S trial Y N ∧
    ∃ T : QG.Scalar.Binding.PrivateBinding.Table sched N, TableBounds T K Khead ∧
      ClockWords S Y motion shell clock N := by
  obtain ⟨price, hp, paid⟩ := exists_stagePrice c ℓ hℓ
  obtain ⟨A, hχ, hμ', hc, hg', hβ, hAdj, hρ, hR, hCap, T, hT, collision, charge, post⟩ :=
    exists_clocked_newton c T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC
  obtain ⟨a₀, ha₀, chooseTrial⟩ := exists_trial_cap c
  obtain ⟨a, hScale, radius, hRadius, later⟩ :=
    post (min aCap a₀) (massFloor/2) (lt_min ha ha₀.1) (half_pos hm)
  obtain ⟨b, mon, ht, step', slow, windows⟩ := later tariff
  obtain ⟨n, cube, choose⟩ := windows E widths (einsteinEnergyStageCost c price (cost a b))
    hL ℓ hℓ hε hη hδ
  obtain ⟨shell, kernel, rays⟩ := physical_rays c cube
  refine ⟨price, hp, paid, A, hχ, hμ', hc, hg', hβ, hAdj, hρ, hR, hCap, T, hT, collision,
    charge, b, mon, ht, step', slow, n, cube, shell, kernel, ?_⟩
  filter_upwards [choose, rays] with visible chooseVisible positions
  obtain ⟨E₀, hE₀, select⟩ := chooseVisible
  refine ⟨E₀, hE₀, ?_⟩
  intro start hstart
  obtain ⟨hStart, tests⟩ := select start hstart
  obtain ⟨W, power, high, layerStart, delta, fastStart, _, onsets, hlog, paidTests, wick, _, stages⟩ :=
    tests fast layer highFloor floor
  have ha' := hScale.2.trans (min_le_right _ _)
  refine ⟨hStart, W, power, a, ⟨hScale.1, le_min (hScale.2.trans (min_le_left _ _))
    (ha'.trans ha₀.2)⟩, delta, fastStart, (le_max_right _ _).trans_lt high, layerStart,
    onsets, hlog, paidTests, wick, ?_⟩
  filter_upwards [stages] with j₀ choice
  obtain ⟨hj, Z, _, motion, rotation, Y, ray, α, hα, profiles⟩ := choice
  refine ⟨hj, Z, motion, Y, rotation, ray, α, hα, ?_⟩
  intro d R hd hR'
  obtain ⟨S, hB, hε', hw, hd', hR'', he, hf, hres, h16, hsoft, _, hcar, fit, counts,
    calibrate, controlled, action, _⟩ := profiles d R hd hR'
  have bound : S.mesh.B < massFloor := hB.trans_lt (hRadius.2.trans_lt (half_lt_self hm))
  have mesh : S.mesh.B < S.design.windows.high := by
    rw [hw]
    exact hB.trans_lt ((le_max_left _ _).trans_lt high)
  refine ⟨S, bound, mesh, hε', hw, hd', hR'', he, hf, hres, h16, hsoft, hcar,
    fit, counts, action, calibrate, ?_⟩
  subst W a start power
  obtain ⟨trial⟩ := chooseTrial S ha' hC ht (slow.mono fun _ hj => hj.1) hL wick controlled
  refine ⟨Z, Y, trial, HEq.rfl, HEq.rfl, rotation, ?_⟩
  intro τ hτ sched
  obtain ⟨K, hK, Khead, hKhead, tables⟩ := eventually_tables c hτ sched
  refine ⟨K, hK, Khead, hKhead, ?_⟩
  intro pair I extra menu prompt
  obtain ⟨clock, live⟩ := exists_registeredCommonClock pair I
    (fun t => ((extra t).afterWindows S.design.windows S.blocks.trialPower).withPrompt menu)
  refine ⟨clock, ?_⟩
  filter_upwards [eventually_ge_atTop prompt, live, clock.eventually_meetingPrices c paidTests wick,
    eventually_before_frames D collision S trial Y hAdj action hη.le, tables]
    with N hp' hLive meet ready table
  obtain ⟨T, bounds⟩ := table
  refine ⟨hp', hLive.1, hLive.2, meet, ready, T, bounds, ?_⟩
  unfold ClockWords
  filter_upwards [eventually_ge_atTop N,
    positions S Y rotation (clock.schedule N) onsets hStart, eventually_ultrasoft S]
    with first floor' install soft
  obtain ⟨starts, _, w, hw', dist⟩ := install
  refine ⟨floor', starts, w, hw', ?_⟩
  intro modes compact dim tolerance positive
  obtain ⟨space, species, floors, use⟩ := dist modes compact dim tolerance positive
  refine ⟨space, species, floors, ?_⟩
  intro P P' hP hP'
  obtain ⟨captures, ⟨word⟩⟩ := use P P' hP hP'
  exact ⟨captures, word, soft word, word.common_windows clock floor'⟩

/-- The original fixed-cost application. -/
abbrev paid_clock (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (highFloor floor : ℝ)
    {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon) :=
  paid_clock_at c T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC aCap massFloor ha hm
    tariff E widths (fun _ _ => cost) hL ℓ hℓ hε hη hδ fast layer highFloor floor D

end QG.Scalar.Integration.Marked
