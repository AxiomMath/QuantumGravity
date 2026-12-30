import QG.Scalar.Integration.ClockLines.RegisteredLineGateLabels
import QG.Scalar.Integration.ClockLines.RegisteredLineMeshJets
import QG.Scalar.Fields.Energy.Preparation.RegularFractionCompactSymbol

/-! Cut off on the original mesh, before applying the projected energy
coordinates. Only the mesh dimension enters the cost of a unit collar. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields QG.Scalar.Geometry NativeAntiWickCoherent
open private regularHeatScheduled_meshOrderPrice_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularFractionCompactSymbol
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

/-- One compact coefficient for the transported fit. The original
Fourier energy bound gives a germ at every spatial translate. -/
structure LineFit (L : LineLaunch D N) where
  symbol : ∀ j, MeshSpace (L.V.stage j).modes → ℝ
  smooth : ∀ j, ContDiff ℝ 4 (symbol j)
  compact : ∀ j, HasCompactSupport (symbol j)
  price : ℕ → ℕ → ℝ
  nonneg : ∀ j m, 0 ≤ price j m
  slow : ∀ m, subpower atTop r (fun j => price j m) 0
  bound : ∀ j m, m ≤ 4 → ∀ p, ‖iteratedFDeriv ℝ m (symbol j) p‖ ≤ price j m
  collar : ∀ j (z : Amp), X 0 (toEnergy units z) →
    xNorm 0 (toEnergy units z) ≤ L.collar.radius j →
    ∀ x : Space3, symbol j =ᶠ[𝓝 (label (L.V.stage j).modes (DS.translate x z))]
      L.collar.extension j ∘ lineMeshEnergy (L.V.stage j)

/-- The additional label radius can be chosen from the occupation
bound. The energy gate itself only needs the radius fixed at launch. -/
theorem LineLaunch.fit (L : LineLaunch D N) (extraRadius : ℕ → ℝ) :
    ∃ B : LineFit L, ∀ j w, ‖w‖ ≤ extraRadius j →
      B.symbol j =ᶠ[𝓝 w] L.collar.extension j ∘ lineMeshEnergy (L.V.stage j) := by
  let S := L.V.stage
  let g j := L.collar.extension j ∘ lineMeshEnergy (S j)
  obtain ⟨Q, hQ, labels, _⟩ := L.rawBounds
  obtain ⟨K, hK, slow, smooth, bound⟩ := lineMesh_jets L.collar
  let R (j : ℕ) := max (Q j) (extraRadius j)
  let χ (j : ℕ) := regularHeatScheduled_meshOrderPrice (S j).modes.d 1
  let price (j : ℕ) := regularHeatCutoffExtensionBound (χ j) (K j)
  have hχ (j i : ℕ) : 0 ≤ χ j i :=
    regularHeatScheduled_meshOrderPrice_nonneg _ (by norm_num) i
  have hχSlow (i : ℕ) : subpower atTop r (fun j => χ j i) 0 :=
    regularHeatScheduled_meshOrderPrice_subpower _ (fun _ => 1) L.V.rank
      (by simpa only [inv_one] using tubeRatio_subpower_const 1) i
  have hPrice (j m : ℕ) : 0 ≤ price j m := by
    unfold price regularHeatCutoffExtensionBound
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hχ j i)) (hK j (m-i))
  have hSlow (m : ℕ) : subpower atTop r (fun j => price j m) 0 := by
    unfold price regularHeatCutoffExtensionBound
    exact tubeRatio_subpower_sum _ fun i _ =>
      tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (hχSlow i))
        (slow (m-i))
  have hStage (j : ℕ) : ∃ B : MeshSpace (S j).modes → ℝ, ContDiff ℝ 4 B ∧
      HasCompactSupport B ∧ (∀ w, ‖w‖ ≤ R j → B =ᶠ[𝓝 w] g j) ∧
      ∀ m ≤ 4, ∀ p, ‖iteratedFDeriv ℝ m B p‖ ≤ price j m := by
    let U := closedBall (0 : MeshSpace (S j).modes) (R j)
    have hOne : (0 : ℝ) < 1 := one_pos
    obtain ⟨f, hf, hfc, hfs, hfEq, hfD⟩ :=
      (regularHeatScheduled_meshCutoffsThrough (d := (S j).modes.d) hOne 4).2 U
        (isCompact_closedBall _ _)
    obtain ⟨B, hB, hComp, _, hEq, _, jets⟩ :=
      regularHeatCutoff_extension_of_profile hOne hf hfc hfs hfEq (χ j) (hχ j) hfD
        (smooth j).contDiffOn (K j) (hK j) (fun m hm p _ => bound j m hm p)
    refine ⟨B, hB, hComp, ?_, jets⟩
    intro w hw
    have hR : 0 ≤ R j := (hQ j).trans (le_max_left _ _)
    change EqOn B (g j) (cthickening 1 (closedBall 0 (R j))) at hEq
    rw [cthickening_closedBall hOne.le hR, add_comm (1 : ℝ)] at hEq
    filter_upwards [closedBall_mem_nhds_of_mem (show w ∈ ball 0 (R j + 1) from
      mem_ball_zero_iff.mpr (hw.trans_lt (lt_add_one _)))] with z hz
    exact hEq hz
  choose B hB hComp hGerm hBound using hStage
  have collar j (z : Amp) (hz : X 0 (toEnergy units z))
      (hM : xNorm 0 (toEnergy units z) ≤ L.collar.radius j) (x : Space3) :=
    hGerm j _ ((labels j z hz hM x).trans (le_max_left _ _))
  exact ⟨⟨B, hB, hComp, price, hPrice, hSlow, hBound, collar⟩,
    fun j w hw => hGerm j w (hw.trans (le_max_right _ _))⟩

end QG.Scalar.Integration.RegisteredClockBlocks
