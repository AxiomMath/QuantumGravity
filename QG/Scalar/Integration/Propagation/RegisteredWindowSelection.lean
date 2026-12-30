import QG.Scalar.Integration.Operations.Schedule
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationSelection

/-! Select the signed collision only once. Its trial stage pays for
the earlier prescribed tests on every meeting dyad and its successor,
including the stage used by the two Einstein colours. The later delay
profiles and the annular lists may depend on this window choice. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Canonical Canonical.RadialDelay
open Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- Fixed-stage prices including both sides of each transition.
The lower neighbour may be smaller by a factor of sixteen. -/
def WindowTests (A : ScheduleInputs) (cost : ℕ → ℝ) (W : Windows) (first : ℕ) : Prop :=
  ∀ r ≥ (2:ℝ)^first,
    let n := W.stage r
    cost n ≤ r ∧ ∀ R : ℝ, r ≤ 16 * R →
      A.stage n R ∧ A.stage (n+1) R ∧ A.startFloor n ≤ R ∧ A.startFloor (n+1) ≤ R

private theorem windowTests {A : ScheduleInputs} (S : StageSchedule A) {cost : ℕ → ℝ}
    {W : Windows} {first : ℕ}
    (h : ∀ r ≥ (2:ℝ)^first, max (cost (W.stage r)) (16 * S.start (W.stage r + 1)) ≤ r) :
    WindowTests A cost W first := by
  intro r hr n
  obtain ⟨ha, hb⟩ := max_le_iff.mp (h r hr)
  refine ⟨ha, ?_⟩
  intro R hR
  have h₁ : S.start (n+1) ≤ R := by
    change 16 * S.start (n+1) ≤ r at hb
    linarith only [hb, hR]
  have h₀ : S.start n ≤ R := (le_add_of_nonneg_right zero_le_one).trans
    ((S.spacing n).trans h₁)
  exact ⟨S.valid n R h₀, S.valid (n+1) R h₁, (S.floor _).trans h₀, (S.floor _).trans h₁⟩

/-- The unadjusted collision is retained for the separate fit. The
post-adjustment values satisfy every requested positive upper cap.
The upper layer and its mesh precede both delay profiles. -/
theorem exists_clocked_collision (c : Constants) (T₀ cap : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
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
      ∀ {ε δ start : ℝ}, 0 < ε → δ ∈ Ioo 0 1 → 0 < start →
      ∀ (fast layer : ℕ) (highFloor floor : ℝ),
      ∃ (W : Windows) (first : ℕ), max B highFloor < W.high ∧
        (2:ℝ)^(layer+1) ≤ W.high ∧ W.δ = δ ∧ W.fastStart = fast ∧
        (∀ r, 3 ≤ W.stage r) ∧
        (∀ r ≥ (2:ℝ)^first, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        WindowTests E cost W first ∧
        (∀ σ, Nonempty (Calibration c W start σ first (einsteinTable c ℓ hℓ))) ∧
      ∀ (d R : ℕ → ℝ), (∀ n : ℕ, d n ∈ Ioc (0 : ℝ) ((2 : ℝ)^(-(n : ℝ)))) →
        (∀ n : ℕ, (2 : ℝ)^(4*n) ≤ R n) → ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃ S : RadialRegistration.Selection c A', S.mesh.B = B ∧ S.mesh.ε = ε ∧
        S.design.windows = W ∧ S.design.d = d ∧ S.design.D = R ∧ S.blocks.a = a ∧
        S.blocks.trialPower = first ∧ floor < S.blocks.Eres ∧ 16 ≤ S.blocks.Eres ∧
        16/a ≤ S.blocks.Eres ∧
        (∀ r ≥ S.blocks.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
        S.fit.region.carrierStart = start ∧ PhysicalFittedMatch S.fit α ∧ FittedCountBound S.fit ∧
        (∀ σ, Nonempty (Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c ℓ hℓ))) := by
  obtain ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge,
      a₀, ha, B₀, hB, post⟩ :=
    RadialRegistration.exists_calibrated_selection c T₀ cap hT₀ hcap budget hb μ contact g C₀ hμ hg
  refine ⟨A, hχ, hμ', hc, hg', hβ, h₀, hρ, hR, hcap', T, hT, D, hcharge, ?_⟩
  intro aCap bCap ha' hb'
  let a := min a₀ aCap
  let B := min B₀ bCap
  refine ⟨a, ⟨lt_min ha ha', min_le_right _ _⟩, B, ⟨lt_min hB hb', min_le_right _ _⟩, ?_⟩
  intro tariff
  obtain ⟨b, hm, ht, hs, hp, widths⟩ := post (a := a) ⟨lt_min ha ha', min_le_left _ _⟩ tariff
  refine ⟨b, hm, ht, hs, hp, ?_⟩
  intro E L cost hL ℓ hℓ ε δ start hε hδ hstart fast layer highFloor floor
  obtain ⟨S₀⟩ := existsSchedule E
  let high := max (max B highFloor + 1) ((2:ℝ)^(layer+1))
  have hh : max B highFloor < high :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  obtain ⟨W, first, hWh, hWδ, hWf, hstage, hslow, hcost, hcal, later⟩ :=
    widths L (fun n => max (cost n) (16 * S₀.start (n+1))) hL ℓ hℓ
      (B := B) ⟨lt_min hB hb', min_le_left _ _⟩ hε
      ((le_max_left B highFloor).trans_lt hh) hδ hstart fast floor
  refine ⟨W, first, hh.trans_eq hWh.symm, (le_max_right _ _).trans hWh.ge, hWδ, hWf,
    hstage, hslow, windowTests S₀ hcost, hcal, ?_⟩
  intro d R hd hR' α hα
  obtain ⟨S, hmB, hmε, hw, hd', hR'', ha'', hf, hmin, h16, hsoft, hs', hcar, hfit, hnum⟩ :=
    later d R hd hR' α hα
  refine ⟨S, hmB, hmε, hw, hd', hR'', ha'', hf, hmin, h16, hsoft, hs', hcar, hfit, hnum, ?_⟩
  rw [hcar, hw, hf]
  exact hcal

end QG.Scalar.Integration.RegisteredContinuation
