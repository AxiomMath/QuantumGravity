import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Integration.Propagation.RegisteredWindowEinstein
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckRegistration

/-! A single clock for the Planck-normalized trial and the local and
global Newton fields. Both delay profiles may use the chosen rows. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Witness QG.Approximation Canonical Canonical.RadialDelay
open ScalarModel.BH (r)
open RegisteredSplitting RegisteredNearby
open Fields (WickVertexCubeFamily newtonSelectedRadial newtonWickCost newtonOpeningBudget)
open Scattering.RadialRegistration (base)
open Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The two rounded fits, including the physical energy band, on
every registered cut using this selected radial factor. -/
def PlanckCuts {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    (b ℓ : ℕ → ℝ) (C₀ : ℝ) : Prop :=
  ∀ {U : UpperClock.Data S.design
    (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (B : PhysicalRadialBounds S.low U), U.fit = S.fit →
  ∀ {r₀ cap horizon : ℝ} (H : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = RadialRegistration.factor S.core B)
    {P : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert),
  let R := newtonSelectedRadial S H F p o B hF
  let X := H.final F p (RadialRegistration.operating S.core o)
  R.upper.fit.flat = S.fit.flat ∧
  ∃ (W : EinsteinStages R.upper.fit.region b ℓ C₀)
    (G : TrialShellBounds X.F.energy (W.rows R.d) (c.mass*R.V.blocks.a) (24*(c.mass/4800)/c.mass))
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) R.upper.fit.region G),
    R.upper.fit.flat = T.joint ∧ W.controls ∧ W.b₀ = c.mass^3/230400 ∧
    newtonOpeningBudget c * Real.sqrt R.V.blocks.a ≤ min 1 W.b₀ ∧
    TrialPlanckBand R.d W completedSectors

/-- Pay the Taylor scale before the reserve sequence, the Wick cost
after the widths, and choose the visible floor after the common cube.
The local rotation and the global masks are available before the
continuations. Calibration and the fitted field action use one fit. -/
theorem exists_clocked_newton (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) (hC : 0 < C₀) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < cap ∧
      ∃ T < T₀, ∃ D : SmoothMixedCollision c A T,
      let A' := adjusted A D.adjustment
      OrderedChargeEquation c A' ∧
      ∀ (aCap bCap : ℝ), 0 < aCap → 0 < bCap →
      ∃ a ∈ Ioc (0:ℝ) aCap, ∃ B ∈ Ioc (0:ℝ) bCap, ∀ tariff : ℕ → ℕ → ℝ,
      ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
        (∀ j ≥ 1, b (j+1) ≤ b j + 1) ∧
        (∀ᶠ j in atTop, b j ≤ j ∧
          ∀ i ≤ b j, |tariff (b j) i| ^ (b j * b j) ≤ Real.log (j : ℝ)) ∧
      ∀ (E : ScheduleInputs) (L cost : ℕ → ℝ), Tendsto L atTop atTop →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {ε η δ : ℝ}, 0 < ε → 0 < η → δ ∈ Ioo 0 1 →
      ∃ n : ℕ, ∃ cube : WickVertexCubeFamily n, ∀ᶠ visible : ℕ in atTop,
      ∃ E₀ > (0 : ℝ), ∀ start ≥ E₀,
        (∀ e ≥ start, c.mass * r visible / 2 < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) ∧
      ∀ (fast layer : ℕ) (highFloor floor : ℝ),
      ∃ (W : Windows) (first : ℕ), max B highFloor < W.high ∧
        (2:ℝ)^(layer+1) ≤ W.high ∧ W.δ = δ ∧ W.fastStart = fast ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        WindowTests E cost W first ∧
        WindowTests E (newtonWickCost c a (fun j => b j) L) W first ∧
        (∀ σ, Nonempty (Calibration c W start σ first (einsteinTable c ℓ hℓ))) ∧
      ∀ᶠ j₀ : ℕ in atTop,
      W.stage (2^first) < j₀ ∧
      ∃ Z : Choice c cube 25 η j₀ W,
        (∀ᶠ N : ℕ in atTop, ∀ (Q : FactorMap (elementaryBoundary c)) {edge price : ℝ},
          OuterBands c edge price Q.map → RegisteredHead.OnStrips (base c) N (Z.regular Q).map) ∧
      ∃ F, QG.Scalar.Laboratory.NewtonLocalRotation Z F ∧
      ∃ Y : NewtonRows Z visible start δ a, QG.Scalar.Laboratory.NewtonRaySum Z (Y.A false) ∧
      ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3),
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) →
      ∃ S : RadialRegistration.Selection c A', S.mesh.B = B ∧ S.mesh.ε = ε ∧
        S.design.windows = W ∧ S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧
        S.blocks.trialPower = first ∧ floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧
        16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        S.fit.region.carrierStart = start ∧ PhysicalFittedMatch S.fit α₀ ∧ FittedCountBound S.fit ∧
        (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c ℓ hℓ))) ∧
        HasControlledEinsteinTrial (fun j => b j) L C₀ S.fit ∧
        FittedFieldAction S.fit ∧ PlanckCuts S (fun j => b j) L C₀ := by
  obtain ⟨a₀, ha₀, planck⟩ := exists_trialPlanckRegistration c
  obtain ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, post⟩ :=
    exists_clocked_einstein_cube c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, ?_⟩
  intro aCap bCap haCap hbCap
  obtain ⟨a, ha, B, hB, later⟩ := post (min a₀ aCap) bCap (lt_min ha₀ haCap) hbCap
  obtain ⟨ha', ha''⟩ := le_min_iff.mp ha.2
  refine ⟨a, ⟨ha.1, ha''⟩, B, hB, ?_⟩
  intro tariff
  obtain ⟨b, hm, ht, hs, hp, widths⟩ := later tariff
  refine ⟨b, hm, ht, hs, hp, ?_⟩
  intro E L cost hL ℓ hℓ ε η δ hε hη hδ
  let wick := newtonWickCost c a (fun j => b j) L
  obtain ⟨n, cube, early⟩ := widths E L (fun j => max (cost j) (wick j))
    (hL.eventually (eventually_gt_atTop 0)) ℓ hℓ hε hη hδ
  refine ⟨n, cube, ?_⟩
  filter_upwards [newton_rows c cube] with visible stages
  obtain ⟨E₀, hE₀, select⟩ := early visible
  refine ⟨E₀, hE₀, ?_⟩
  intro start hstart
  obtain ⟨hCost, tests⟩ := select start hstart
  refine ⟨hCost, ?_⟩
  intro fast layer highFloor floor
  obtain ⟨W, first, hWh, hLayer, hWδ, hWf, hstage, hOnsets, hslow, pay, hcal, late⟩ :=
    tests fast layer highFloor floor
  have hTests : WindowTests E cost W first :=
    fun t h => ⟨(le_max_left _ _).trans (pay t h).1, (pay t h).2⟩
  have hWick : WindowTests E wick W first :=
    fun t h => ⟨(le_max_right _ _).trans (pay t h).1, (pay t h).2⟩
  refine ⟨W, first, hWh, hLayer, hWδ, hWf, hstage, hOnsets, hslow, hTests, hWick, hcal, ?_⟩
  filter_upwards [late, stages] with j₀ trial rows
  obtain ⟨hj, Z, strips, α₀, hα₀, profiles⟩ := trial
  obtain ⟨⟨F, rotation⟩, choose⟩ := rows hOnsets Z
  obtain ⟨Y⟩ := choose start hδ.1 ha.1
  refine ⟨hj, Z, strips, F, rotation, Y, Y.ray, α₀, hα₀, ?_⟩
  intro d R hd hR'
  obtain ⟨S, hmB, hmε, hw, hd', hR'', he, hf, hmin, h16, hsoft, hs', hcar, hfit, hnum,
      calibrate, hTrial, hAction⟩ := profiles d R hd hR'
  have price : WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) L)
      S.design.windows S.blocks.trialPower := by
    rw [he, hw, hf]
    exact hWick
  exact ⟨S, hmB, hmε, hw, hd', hR'', he, hf, hmin, h16, hsoft, hs', hcar, hfit, hnum,
    calibrate, hTrial, hAction,
    planck S (he.trans_le ha') hTrial hC (tendsto_natCast_atTop_atTop.comp ht) hL price⟩

end QG.Scalar.Integration.RegisteredContinuation
