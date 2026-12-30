import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingColour
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Scattering.DatedPackets.DatedGapSingle

/-! The scheduled colour estimates on the two flows of the selected rotation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Scattering QG.Scalar.Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open private splitting_stagePrice_bound from QG.Scalar.Fields.Returns.Closing.RareReturnSplittingWindowGraphs

variable {c : Constants} {N q₀ j₀ : ℕ} {ε : ℝ} {W : Windows}
  {C : WickVertexCubeFamily N}

private theorem scheduledClosing_cap_price (Z : Choice c C q₀ ε j₀ W) (q : ℕ) :
    ∃ B > (0 : ℝ), ∀ n, wickVertexDyadicStageLength (Z.window.J n)^(123+q) *
      Real.sqrt ((Z.window.cap n : ℝ)+1) / (2 : ℝ)^(Z.window.d+n) ≤ B := by
  obtain ⟨B, hB, hPrice⟩ := splitting_stagePrice_bound (123+q)
  refine ⟨B, hB, fun n => ?_⟩
  let r := (2 : ℝ)^(Z.window.d+n)
  have hd := Z.start
  have hr : 2 ≤ r := by
    simpa only [r, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 1 ≤ Z.window.d+n)
  obtain ⟨hj, hjMax⟩ := Z.window.stage n
  have hLength := (wickVertexDyadic_stagePrice (one_le_pow₀ (by norm_num)) hj hjMax).1
  have hc := Nat.cast_le (α := ℝ).mpr (Z.scheduled.cap_bound n)
  push_cast at hc
  have hCap : (Z.window.cap n : ℝ) ≤ 2*r^2*(Z.window.J n)^(-1/8 : ℝ) := by
    refine hc.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (wickVertexDyadic_capStageBound hr hj hjMax hCap)
    (pow_nonneg (zero_le_one.trans hLength) _)).trans (hPrice _ hj)

/-- At every fixed energy order the actual two colours have scheduled
remainders on the selected gap prefix, uniformly for signed strengths
and all scalar input labels in the common annulus and norm bound. -/
theorem rareReturn_scheduledClosing_selected_colourBounds
    (Z : Choice c C q₀ ε j₀ W) (D : RareGapCut)
    (hFirst : D.first = Z.window.d) (hFirstStage : D.firstStage = j₀)
    (hProfile : D.rho = QG.Scalar.Integration.RegisteredSplitting.profile c)
    (hMatch : ∀ n, D.stage ((2:ℝ)^(Z.window.d+n)) = W.stage ((2:ℝ)^(Z.window.d+n)))
    (Tstage : ℕ → ℝ) (h₃ : 2 ≤ Tstage 3) (hGrow : ∀ j ≥ 3, Tstage j ^ 4 ≤ Tstage (j+1))
    (hStage : ∀ t, 3 < D.stage t → Tstage (D.stage t) ≤ t) :
    ∃ V : Fin 2 → ℝ → Unitary completedHilbert completedHilbert,
      Z.inner.map = (V 0 1).trans (V 1 1) ∧
      ∀ {r R N₀ p : ℝ}, 0 < r → 0 < R → 0 ≤ N₀ → 0 ≤ p →
        ∃ K₁ K₂ : ℝ → ℝ, subpower atTop id K₁ 0 ∧ subpower atTop id K₂ 0 ∧
          RareReturnScheduledClosingColourBounds completedSectors c (lateShear c) whiteBasis
            D Z.window.d V r R N₀ p K₁ K₂ := by
  let w := Z.window
  obtain ⟨U, Y, V, hU, hY, hV, hRotation⟩ := Z.rotation
  refine ⟨V, hRotation, ?_⟩
  intro r R N₀ p hr hR hN hp
  obtain ⟨q, hq⟩ := exists_nat_ge (2*p)
  obtain ⟨B, hB, hPrice⟩ := scheduledClosing_cap_price Z q
  have hStoneEx (i : Fin 2) : ∃ G : Spectrum completedHilbert, Stone G (V i) := by
    obtain ⟨G, hPhase, _⟩ := poleColour_windowGraph C c (QG.Scalar.Integration.RegisteredSplitting.ramp c)
      (QG.Scalar.Integration.RegisteredSplitting.profile_spec c).1 (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).1
      (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).2 completedSectors Z.start
      w.J w.stage w.I w.cap w.F w.bounded w.cutoff w.energy w.square i w.meets w.covers
      (U i) (hU i) (Y i) (V i) (hY i) (hV i)
    obtain ⟨G', hG', _⟩ := rareReturn_physicalColour_signedStone c G (V i) hPhase
    exact ⟨G', hG'⟩
  choose G hStone using hStoneEx
  have hCommon (i : Fin 2) : U i = U 0 := by
    funext j n
    apply ContinuousLinearMap.ext
    intro v
    exact ext_inner_left ℂ fun u => (hU i j n u v).trans (hU 0 j n u v).symm
  have hIndex (n : ℕ) : w.J n = D.stage ((2:ℝ)^(w.d+n)) :=
    (Z.scheduled.index n).trans (by rw [hMatch n])
  have hActive (n : ℕ) : D.firstStage ≤ D.stage ((2:ℝ)^(w.d+n)) := by
    rw [hFirstStage, hMatch n]
    exact ((Z.scheduled.start (w.d+n)).mp (Nat.le_add_right w.d n)).2
  exact rareReturn_scheduledClosing_colourErrors C completedSectors c (lateShear c) whiteBasis
    D (QG.Scalar.Integration.RegisteredSplitting.ramp c) rfl Z.start hFirst w.J w.stage hIndex hActive
    w.I w.cap w.F w.bounded w.cutoff
    (fun n => datedGap_plateau Z.scheduled Z.start n (by omega))
    (fun n => datedGap_plateau Z.scheduled Z.start n le_rfl)
    w.energy w.square (U 0) Y V G hStone q hB.le Tstage h₃ hGrow hStage hr hR hN hp hq
    w.meets w.covers hPrice (by simpa only [hProfile] using hU 0)
    (fun i M t u => by simpa only [hCommon i] using hY i M t u) hV

end QG.Scalar.Dynamics.Radiation
