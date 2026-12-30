import QG.Scalar.Integration.Propagation.RegisteredFittedPrices
import QG.Scalar.Integration.Experiments.RegisteredProfileWord

/-! Pay the ordinary frozen slices and the global momentum rate
before choosing the windows. Intersect the global position tests
with the two onset tails, before any choice of delay profiles. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson Witness Fields Scattering QG.Scalar.Laboratory
open Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries RegisteredContinuation RegisteredNearby
open RegisteredPaidEntry (PaidEntrance)

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The original caps, both window estimates, the signed trial
and the global position floor refer to the same adjusted collision.
The rate can depend on the actual scale and whole slow index sequence. -/
theorem paid_profiles_at (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost : ℕ → ℝ)
    (rate : ℝ → (ℕ → ℕ) → ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (highFloor floor : ℝ)
    {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon) :
    ∃ price : ℕ → ℝ, (∀ j, 1 ≤ price j) ∧ PaidEntrance c ℓ hℓ price ∧
    ∃ A : CollisionData, A.χ = Scattering.step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < cap ∧ A.Rs ≤ 1/2 ∧
    ∃ T < T₀, ∃ collision : SmoothMixedCollision c A T,
      OrderedChargeEquation c (adjusted A collision.adjustment) ∧
      UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment) ∧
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
      WindowTests E (einsteinEnergyStageCost c price cost) W power ∧
      WindowTests E (newtonWindowCost cost (rate a b)) W power ∧
      WindowTests E (newtonWickCost c a (fun j => b j) widths) W power ∧
    ∀ᶠ j₀ : ℕ in atTop, W.stage (2^power) < j₀ ∧
    ∃ (Z₀ : RegisteredSplitting.Choice c cube 25 η j₀ W)
      (motion : Bool → NewtonLocalGroup c) (Y₀ : NewtonRows Z₀ visible start δ a),
      NewtonLocalRotation Z₀ motion ∧ NewtonRaySum Z₀ (Y₀.A false) ∧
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
      HEq Z Z₀ ∧ HEq Y Y₀ ∧ NewtonLocalRotation Z motion ∧
      (∀ s : Schedule, ∃ D₀ : ℕ → ℝ, ∀ d ≥ D₀, NewtonProfileArcs c s visible
        (fun j => S.design.windows.stage (r j)) Y.K (Y.A true) (nearTest c S.design.g d)) ∧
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
      clock.MeetingPrices c E price (newtonWindowCost cost (rate S.blocks.a b))
        (newtonWickCost c S.blocks.a (fun j => b j) widths) N ∧
      BeforeFrames D collision S trial Y N ∧
    ∃ T : QG.Scalar.Binding.PrivateBinding.Table sched N, TableBounds T K Khead ∧
      ClockWords S Y motion shell clock N := by
  obtain ⟨limits, _, positive, below, supply⟩ := exists_upperFrozenReserve budget hb
  obtain ⟨price, hp, paid, A, hχ, hμ', hc, hg', hβ, hAdj, hρ, hR, hCap, T, hT, collision, charge,
    b, mon, ht, step', slow, n, cube, shell, kernel, rows⟩ :=
    paid_clock_at c T₀ (min cap (1/2)) hT₀ (lt_min hcap (by norm_num)) limits positive
      μ contact g C hμ hg hC aCap massFloor ha hm tariff E widths
      (fun a b => newtonWindowCost cost (rate a b))
      hL ℓ hℓ hε hη hδ fast layer highFloor floor D
  have frozen := supply (adjusted A collision.adjustment) (fun j => (hR j).le) (packets (base c))
  refine ⟨price, hp, paid, A, hχ, hμ', hc, hg', hβ, hAdj, hρ,
    fun j => (hR j).trans_le (below j), hCap.trans_le (min_le_left _ _),
    (le_max_right _ _).trans (hCap.le.trans (min_le_right _ _)), T, hT, collision, charge, frozen,
    b, mon, ht, step', slow, n, cube, shell, kernel, ?_⟩
  filter_upwards [rows, newton_global_arcs c cube] with visible select global
  obtain ⟨E₀, hE, startAt⟩ := select
  refine ⟨E₀, hE, ?_⟩
  intro start hs
  obtain ⟨startTests, W, power, a, scale, delta, fast', high, first, onset, log, tests,
    wick, stages⟩ := startAt start hs
  obtain ⟨ordinary, ratePaid⟩ := profile_windows tests
  refine ⟨startTests, W, power, a, scale, delta, fast', high, first, onset, log,
    ordinary, ratePaid, wick, ?_⟩
  filter_upwards [stages, global] with j₀ stage arcs
  obtain ⟨hj, Z₀, motion, Y₀, hrot, rays, α, hα, choose⟩ := stage
  refine ⟨hj, Z₀, motion, Y₀, hrot, rays, α, hα, ?_⟩
  intro d R hd hR'
  obtain ⟨S, hB, hh, mesh, hw, delay, scale', ha', ht', he, h16, soft, carrier,
    fit, count, act, cal, Z, Y, trial, hz, hy, rotation, tables⟩ := choose d R hd hR'
  exact ⟨S, hB, hh, mesh, hw, delay, scale', ha', ht', he, h16, soft, carrier, fit,
    count, act, cal, Z, Y, trial, hz, hy, rotation,
    arcs Y hδ.1 S.fit.region.a_pos S.design.g, tables⟩

/-- The fixed-rate profile choice. -/
abbrev paid_profiles (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C)
    (aCap massFloor : ℝ) (ha : 0 < aCap) (hm : 0 < massFloor)
    (tariff : ℕ → ℕ → ℝ) (E : ScheduleInputs) (widths cost rate : ℕ → ℝ)
    (hL : Tendsto widths atTop atTop) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hδ : δ ∈ Ioo 0 1)
    (fast layer : ℕ) (highFloor floor : ℝ)
    {r₀ limit horizon : ℝ} (D : RegisteredSlab c r₀ limit horizon) :=
  paid_profiles_at c T₀ cap hT₀ hcap budget hb μ contact g C hμ hg hC aCap massFloor ha hm
    tariff E widths cost (fun _ _ => rate) hL ℓ hℓ hε hη hδ fast layer highFloor floor D

end QG.Scalar.Integration.Marked
