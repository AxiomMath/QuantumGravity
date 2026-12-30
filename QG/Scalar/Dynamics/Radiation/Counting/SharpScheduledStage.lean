import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Scattering.Radial.RadialSelection
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters

/-! A paid stage threshold for the gap cutoff of the selected splitting. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Canonical QG.Scalar.Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice StageBound)

variable {c : Constants} {N q₀ j₀ : ℕ} {ε : ℝ} {W : Windows}
  {C : WickVertexCubeFamily N}

/-- Include this threshold in the cost supplied to the radial selection. -/
def rareReturn_scheduledClosing_stageThreshold (j : ℕ) : ℝ :=
  2^(4^(j-3) : ℕ)

theorem rareReturn_scheduledClosing_stageThreshold_three :
    2 ≤ rareReturn_scheduledClosing_stageThreshold 3 := by
  norm_num [rareReturn_scheduledClosing_stageThreshold]

theorem rareReturn_scheduledClosing_stageThreshold_grow (j : ℕ) (hj : 3 ≤ j) :
    rareReturn_scheduledClosing_stageThreshold j ^ 4 ≤
      rareReturn_scheduledClosing_stageThreshold (j+1) := by
  have hNext : j+1-3 = (j-3)+1 := by omega
  simp only [rareReturn_scheduledClosing_stageThreshold, hNext, pow_succ, pow_mul, le_refl]

private def scheduledClosing_stage (W : Windows) (d : ℕ) (t : ℝ) : ℕ :=
  if (2:ℝ)^d ≤ t then W.stage t else 3

private theorem scheduledClosing_stage_tendsto (W : Windows) (d : ℕ) :
    Tendsto (scheduledClosing_stage W d) atTop atTop :=
  W.unbounded.congr' ((eventually_ge_atTop ((2:ℝ)^d)).mono fun _ ht => (ite_eq_left ht).symm)

/-- The auxiliary gap schedule reads the registered stage on every
active splitting dyad. The value below the first dyad is three. -/
def rareReturn_scheduledClosing_gapCut (c : Constants) (W : Windows) (j₀ d : ℕ) : RareGapCut :=
  RareGapCut.ofShear (lateShear c).cut d j₀ (scheduledClosing_stage W d)
    (scheduledClosing_stage_tendsto W d)

theorem rareReturn_scheduledClosing_gapCut_stage (c : Constants) (W : Windows) (j₀ d n : ℕ) :
    (rareReturn_scheduledClosing_gapCut c W j₀ d).stage ((2:ℝ)^(d+n)) =
      W.stage ((2:ℝ)^(d+n)) :=
  ite_eq_left (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right d n))

/-- A splitting started after the stage at the budget radius uses the
already paid threshold at every stage above three of the auxiliary gap. -/
theorem rareReturn_scheduledClosing_gapCut_threshold (Z : Choice c C q₀ ε j₀ W) {r₀ : ℝ}
    (hLate : W.stage r₀ < j₀)
    (hPaid : ∀ t ≥ r₀, rareReturn_scheduledClosing_stageThreshold (W.stage t) ≤ t) :
    let D := rareReturn_scheduledClosing_gapCut c W j₀ Z.window.d
    ∀ t, 3 < D.stage t → rareReturn_scheduledClosing_stageThreshold (D.stage t) ≤ t := by
  intro D t ht
  have hFirst : r₀ < (2:ℝ)^Z.window.d := by
    refine lt_of_not_ge fun h => ?_
    have hLive := ((Z.scheduled.start Z.window.d).mp le_rfl).2
    exact hLate.not_ge (hLive.trans (W.increasing h))
  change 3 < scheduledClosing_stage W Z.window.d t at ht
  have hActive : (2:ℝ)^Z.window.d ≤ t := by
    by_contra h
    simp [scheduledClosing_stage, h] at ht
  change rareReturn_scheduledClosing_stageThreshold (scheduledClosing_stage W Z.window.d t) ≤ t
  rw [scheduledClosing_stage, ite_eq_left hActive]
  exact hPaid t (hFirst.le.trans hActive)

/-- The splitting start may be chosen after any given budget radius
without changing the radial windows. -/
theorem rareReturn_scheduledClosing_exists_choice
    (c : Constants) (q : ℕ) {ε : ℝ} (hε : 0 < ε) (W : Windows) (r₀ : ℝ) :
    ∃ (N : ℕ) (C : WickVertexCubeFamily N) (j₀ : ℕ),
      W.stage r₀ < j₀ ∧ Nonempty (Choice c C q ε j₀ W) := by
  obtain ⟨N, C, j, _, hChoice⟩ := QG.Scalar.Integration.RegisteredSplitting.exists_choice c q hε
  obtain ⟨r₁, hLog⟩ := eventually_atTop.mp W.slow
  let j₀ := max j (max (W.stage r₀ + 1) (W.stage r₁ + 1))
  have h₀ : W.stage r₀ < j₀ := (Nat.lt_succ_self _).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have h₁ : W.stage r₁ < j₀ := (Nat.lt_succ_self _).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))
  have hStage : StageBound c W j₀ := by
    intro k _ hk
    apply hLog
    exact le_of_not_gt fun h => h₁.not_ge (hk.trans (W.increasing h.le))
  exact ⟨N, C, j₀, h₀, hChoice j₀ (le_max_left _ _) W hStage⟩

/-- Apply the radial selection's cost continuation with the original cost
and the stage threshold. The later splitting uses those selected windows. -/
theorem rareReturn_scheduledClosing_select_paid
    {A : CollisionData} (q : ℕ) {ε : ℝ} (hε : 0 < ε) (cost : ℕ → ℝ)
    {P : RadialRegistration.Selection c A → Prop}
    (select : ∀ budget : ℕ → ℝ, ∃ S : RadialRegistration.Selection c A, P S ∧
      ∀ t ≥ CellRegion.scale S.blocks.trialPower, budget (S.design.windows.stage t) ≤ t) :
    ∃ S : RadialRegistration.Selection c A, P S ∧
      (∀ t ≥ CellRegion.scale S.blocks.trialPower, cost (S.design.windows.stage t) ≤ t) ∧
      (∀ t ≥ CellRegion.scale S.blocks.trialPower,
        rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) ∧
      ∃ (N : ℕ) (C : WickVertexCubeFamily N) (j₀ : ℕ),
        S.design.windows.stage (CellRegion.scale S.blocks.trialPower) < j₀ ∧
        Nonempty (Choice c C q ε j₀ S.design.windows) := by
  obtain ⟨S, hS, hPaid⟩ := select fun j => max (cost j) (rareReturn_scheduledClosing_stageThreshold j)
  exact ⟨S, hS, fun t ht => (max_le_iff.mp (hPaid t ht)).1,
    fun t ht => (max_le_iff.mp (hPaid t ht)).2,
    rareReturn_scheduledClosing_exists_choice c q hε S.design.windows
      (CellRegion.scale S.blocks.trialPower)⟩

end QG.Scalar.Dynamics.Radiation
