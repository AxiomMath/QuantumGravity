import QG.Scalar.Integration.Propagation.RegisteredWindowSelection
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Integration.Placement.RegisteredOccupiedFactor
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationOnsets

/-! The clocked collision and its window tests with the Einstein trial
and the physical field action retained at the selected parameter. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Witness Canonical Canonical.RadialDelay
open ScalarModel.BH (r)
open RegisteredSplitting
open Fields (WickVertexCubeFamily)
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open Scattering Scattering.ParticleCalibration
open private windowTests from QG.Scalar.Integration.Propagation.RegisteredWindowSelection

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Fix the cube before the visible floor. The carrier start may
then depend on that floor, and the trial stages can still run through
any sufficiently late tail after the windows have been fixed. -/
theorem exists_clocked_einstein_cube (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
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
      ∀ (E : ScheduleInputs) (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {ε η δ : ℝ}, 0 < ε → 0 < η → δ ∈ Ioo 0 1 →
      ∃ n : ℕ, ∃ cube : WickVertexCubeFamily n, ∀ visible : ℕ,
      ∃ E₀ > (0 : ℝ), ∀ start ≥ E₀,
        (∀ e ≥ start, c.mass * r visible / 2 < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) ∧
      ∀ (fast layer : ℕ) (highFloor floor : ℝ),
      ∃ (W : Windows) (first : ℕ), max B highFloor < W.high ∧
        (2:ℝ)^(layer+1) ≤ W.high ∧ W.δ = δ ∧ W.fastStart = fast ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        WindowTests E cost W first ∧
        (∀ σ, Nonempty (Calibration c W start σ first (einsteinTable c ℓ hℓ))) ∧
      ∀ᶠ j₀ : ℕ in atTop,
      W.stage (2^first) < j₀ ∧
      ∃ Z : Choice c cube 25 η j₀ W,
        (∀ᶠ N : ℕ in atTop, ∀ (Q : FactorMap (elementaryBoundary c)) {edge price : ℝ},
          OuterBands c edge price Q.map → RegisteredHead.OnStrips (base c) N (Z.regular Q).map) ∧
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
        FittedFieldAction S.fit := by
  obtain ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge,
      a₀, ha, B₀, hB, post⟩ :=
    RadialRegistration.exists_calibrated_field_selection_controlled
      c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, ?_⟩
  intro aCap bCap ha' hb'
  let a := min a₀ aCap
  let B := min B₀ bCap
  refine ⟨a, ⟨lt_min ha ha', min_le_right _ _⟩, B, ⟨lt_min hB hb', min_le_right _ _⟩, ?_⟩
  intro tariff
  obtain ⟨b, hm, ht, hs, hp, widths⟩ := post (a := a) ⟨lt_min ha ha', min_le_left _ _⟩ tariff
  refine ⟨b, hm, ht, hs, hp, ?_⟩
  intro E L cost hL ℓ hℓ ε η δ hε hη hδ
  obtain ⟨n, cube, j, _, hChoice⟩ := exists_choice c 25 hη
  refine ⟨n, cube, ?_⟩
  intro visible
  obtain ⟨E₀, hE₀, hE⟩ := occupied_start c (B := c.mass * r visible)
    (mul_pos (mass_pos c) (by unfold r; positivity))
  refine ⟨E₀, hE₀, ?_⟩
  intro start hs'
  have hstart := hE₀.trans_le hs'
  refine ⟨fun e he => hE e (hs'.trans he), ?_⟩
  intro fast layer highFloor floor
  obtain ⟨S₀⟩ := existsSchedule E
  let high := max (max B highFloor + 1) ((2:ℝ)^(layer+1))
  have hh : max B highFloor < high :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  obtain ⟨W, first, hWh, hWδ, hWf, hstage, hOnsets, hslow, hcost, hcal, α₀, hα₀, later⟩ :=
    widths L (fun n => max (cost n) (16 * S₀.start (n+1))) hL ℓ hℓ
      (B := B) ⟨lt_min hB hb', min_le_left _ _⟩ hε
      ((le_max_left B highFloor).trans_lt hh) hδ hstart fast floor
  refine ⟨W, first, hh.trans_eq hWh.symm, (le_max_right _ _).trans hWh.ge, hWδ, hWf,
    hstage, hOnsets, hslow, windowTests S₀ hcost, hcal, ?_⟩
  filter_upwards [eventually_ge_atTop j, eventually_gt_atTop (W.stage (2^first))] with j₀ hj hj₀
  obtain ⟨Z⟩ := hChoice j₀ hj W (stageBound_of_trial hslow hj₀)
  refine ⟨hj₀, Z, Z.outer_strips, α₀, hα₀, ?_⟩
  intro d R hd hR'
  have hα : α₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hα₀.1, hα₀.2.trans (by norm_num)⟩
  obtain ⟨S, hmB, hmε, hw, hd', hR'', ha'', hf, hmin, h16, hsoft, hs', hcar, hfit, hnum,
      hTrial, hAction⟩ := later d R hd hR' α₀ hα
  refine ⟨S, hmB, hmε, hw, hd', hR'', ha'', hf, hmin, h16, hsoft, hs', hcar, hfit, hnum,
    ?_, hTrial, hAction rfl⟩
  rw [hcar, hw, hf]
  exact hcal

/-- Choose the occupied floor before the windows. The same splitting
and its uniform vacancy tail are fixed before either delay profile.
The action at the selected parameter and the controlled Einstein
trial are on the same fitted region. -/
theorem exists_clocked_einstein_late (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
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
      ∀ (E : ScheduleInputs) (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {ε η δ : ℝ}, 0 < ε → 0 < η → δ ∈ Ioo 0 1 → ∀ visible : ℕ,
      ∃ E₀ > (0 : ℝ), ∀ start ≥ E₀,
        (∀ e ≥ start, c.mass * r visible / 2 < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) ∧
      ∀ (fast layer : ℕ) (highFloor floor : ℝ),
      ∃ (W : Windows) (first : ℕ), max B highFloor < W.high ∧
        (2:ℝ)^(layer+1) ≤ W.high ∧ W.δ = δ ∧ W.fastStart = fast ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        WindowTests E cost W first ∧
        (∀ σ, Nonempty (Calibration c W start σ first (einsteinTable c ℓ hℓ))) ∧
      ∃ n : ℕ, ∃ cube : WickVertexCubeFamily n, ∀ᶠ j₀ : ℕ in atTop,
      W.stage (2^first) < j₀ ∧
      ∃ Z : Choice c cube 25 η j₀ W,
        (∀ᶠ N : ℕ in atTop, ∀ (Q : FactorMap (elementaryBoundary c)) {edge price : ℝ},
          OuterBands c edge price Q.map → RegisteredHead.OnStrips (base c) N (Z.regular Q).map) ∧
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
        FittedFieldAction S.fit := by
  obtain ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, post⟩ :=
    exists_clocked_einstein_cube c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, ?_⟩
  intro aCap bCap ha hb'
  obtain ⟨a, ha', B, hB, later⟩ := post aCap bCap ha hb'
  refine ⟨a, ha', B, hB, ?_⟩
  intro tariff
  obtain ⟨b, hm, ht, hs, hp, widths⟩ := later tariff
  refine ⟨b, hm, ht, hs, hp, ?_⟩
  intro E L cost hL ℓ hℓ ε η δ hε hη hδ visible
  obtain ⟨n, cube, early⟩ := widths E L cost hL ℓ hℓ hε hη hδ
  obtain ⟨E₀, hE₀, select⟩ := early visible
  refine ⟨E₀, hE₀, ?_⟩
  intro start hstart
  obtain ⟨hCost, tests⟩ := select start hstart
  refine ⟨hCost, ?_⟩
  intro fast layer highFloor floor
  obtain ⟨W, first, hWh, hLayer, hWδ, hWf, hstage, hOnsets, hslow, hw, hcal, late⟩ :=
    tests fast layer highFloor floor
  exact ⟨W, first, hWh, hLayer, hWδ, hWf, hstage, hOnsets, hslow, hw, hcal, n, cube, late⟩

/-- The single-floor selector used for the original fitted application. -/
theorem exists_clocked_einstein (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hcap : 0 < cap) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g C₀ : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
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
      ∀ (E : ScheduleInputs) (L cost : ℕ → ℝ), (∀ᶠ j in atTop, 0 < L j) →
      ∀ (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      ∀ {ε η δ : ℝ}, 0 < ε → 0 < η → δ ∈ Ioo 0 1 → ∀ visible : ℕ,
      ∃ E₀ > (0 : ℝ), ∀ start ≥ E₀,
        (∀ e ≥ start, c.mass * r visible / 2 < c.mass * e ∧ (Real.log e)^3 / e ≤ 1) ∧
      ∀ (fast layer : ℕ) (highFloor floor : ℝ),
      ∃ (W : Windows) (first : ℕ), max B highFloor < W.high ∧
        (2:ℝ)^(layer+1) ≤ W.high ∧ W.δ = δ ∧ W.fastStart = fast ∧
        (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧
        (∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        WindowTests E cost W first ∧
        (∀ σ, Nonempty (Calibration c W start σ first (einsteinTable c ℓ hℓ))) ∧
      ∃ n : ℕ, ∃ cube : WickVertexCubeFamily n, ∃ j₀ > W.stage (2^first),
      ∃ Z : Choice c cube 25 η j₀ W,
        (∀ᶠ N : ℕ in atTop, ∀ (Q : FactorMap (elementaryBoundary c)) {edge price : ℝ},
          OuterBands c edge price Q.map → RegisteredHead.OnStrips (base c) N (Z.regular Q).map) ∧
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
        FittedFieldAction S.fit := by
  obtain ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, post⟩ :=
    exists_clocked_einstein_late c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, ?_⟩
  intro aCap bCap ha hb'
  obtain ⟨a, ha', B, hB, later⟩ := post aCap bCap ha hb'
  refine ⟨a, ha', B, hB, ?_⟩
  intro tariff
  obtain ⟨b, hm, ht, hs, hp, widths⟩ := later tariff
  refine ⟨b, hm, ht, hs, hp, ?_⟩
  intro E L cost hL ℓ hℓ ε η δ hε hη hδ visible
  obtain ⟨E₀, hE₀, select⟩ := widths E L cost hL ℓ hℓ hε hη hδ visible
  refine ⟨E₀, hE₀, ?_⟩
  intro start hstart
  obtain ⟨hCost, tests⟩ := select start hstart
  refine ⟨hCost, ?_⟩
  intro fast layer highFloor floor
  obtain ⟨W, first, hWh, hLayer, hWδ, hWf, hstage, hOnsets, hslow, hw, hcal, n, cube, late⟩ :=
    tests fast layer highFloor floor
  exact ⟨W, first, hWh, hLayer, hWδ, hWf, hstage, hOnsets, hslow, hw, hcal, n, cube, late.exists⟩

end QG.Scalar.Integration.RegisteredContinuation
