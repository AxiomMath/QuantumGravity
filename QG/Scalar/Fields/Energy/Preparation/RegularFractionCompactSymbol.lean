import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledReadSymbol
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeMeshKernel
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

/-! A single fraction symbol per installed stage through its paid derivative order. -/

noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeRadialRatio

open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow tubeRatio_subpower_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

private theorem regularHeatScheduled_meshOrderPrice_subpower (d : ℕ → ℕ) (a : ℕ → ℝ)
    (hd : subpower atTop r (fun j => (d j : ℝ)) 0)
    (ha : subpower atTop r (fun j => (a j)⁻¹) 0) (n : ℕ) :
    subpower atTop r (fun j => regularHeatScheduled_meshOrderPrice (d j) (a j) n) 0 :=
  tubeRatio_subpower_pow
    (tubeRatio_subpower_mul
      (tubeRatio_subpower_mul ha (tubeRatio_subpower_const _))
      (tubeRatio_subpower_pow (tubeRatio_subpower_add hd (tubeRatio_subpower_const 1)) 2)) n

private theorem fractionProfile_subpower {s : Schedule} (S : ∀ j, Stage s j)
    (L N M D : ℕ → ℕ → ℝ)
    (hL : ∀ m, subpower atTop r (fun j => L j m) 0)
    (hN : ∀ m, subpower atTop r (fun j => N j m) 0)
    (hM : ∀ m, subpower atTop r (fun j => M j m) 0)
    (hD : ∀ m, subpower atTop r (fun j => D j m) 0)
    (n : ℕ) :
    subpower atTop r (fun j => regularHeatScheduled_profilePrice (S j) (L j) (N j) (M j) (D j) n) 0 := by
  have hProjection : subpower atTop r (fun j => ‖regularHeatMeshProjection (S j)‖) 0 := by
    intro δ hδ
    filter_upwards [tubeRatio_subpower_const 1 δ hδ] with j hj
    exact (abs_of_nonneg (norm_nonneg _)).trans_le
      ((regularHeatMeshProjection_norm_le_one (S j)).trans (by simpa only [abs_one] using hj))
  unfold regularHeatScheduled_profilePrice regularHeatCutoffExtensionBound
  refine tubeRatio_subpower_sum _ fun i _ => tubeRatio_subpower_mul
    (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (hN i)) ?_
  refine tubeRatio_subpower_mul (tubeRatio_subpower_sum _ fun k _ =>
    tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (hL k)) ?_)
    (tubeRatio_subpower_pow hProjection _)
  refine tubeRatio_subpower_sum _ fun l _ => tubeRatio_subpower_mul
    (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (hM l)) (hD _)

/-- One compact extension serves all orders up to the paid depth. The
inner collar is in the coefficient sup norm, the outer collar is in the
Euclidean pre-projection mesh, and both derivative prices are subpower in
the dyadic radii. Agreement holds at each covered active label where its
original geometric tube applies, and at every inactive covered label. -/
theorem regularFraction_compact_symbol {s : Schedule} (S : ∀ j, Stage s j) (start : ℕ)
    (U : ∀ j, Set (MeshSpace (S j).modes)) (a b : ℕ → ℝ) (depth : ℕ → ℕ)
    (V : ∀ j, Set (Coeff (S j)))
    (hV : ∀ j ≥ start, V j = closure (projectCoefficients (S j) ''
      {w ∈ U j | (S j).edge < probePower (S j).probe
        (amplitude (S j) (projectCoefficients (S j) w))}))
    (hValid : ∀ j ≥ start, (S j).valid) (hU : ∀ j ≥ start, IsCompact (U j))
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (haSlow : subpower atTop r (fun j => (a j)⁻¹) 0)
    (hbSlow : subpower atTop r (fun j => (b j)⁻¹) 0)
    (hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0)
    (M D : ℕ → ℕ → ℝ) (hM₀ : ∀ j n, 0 ≤ M j n) (hD₀ : ∀ j n, 0 ≤ D j n)
    (hMSlow : ∀ n, subpower atTop r (fun j => M j n) 0)
    (hDSlow : ∀ n, subpower atTop r (fun j => D j n) 0)
    (hRatio : ∀ j ≥ start, ContDiffOn ℝ (depth j) (ratio (S j)) (thickening (4 * a j) (V j)))
    (hM : ∀ j ≥ start, ∀ n ≤ depth j, ∀ p ∈ thickening (4 * a j) (V j),
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier (S j)) p‖ ≤ M j n)
    (hD : ∀ j ≥ start, ∀ n ≤ depth j, ∀ p ∈ thickening (4 * a j) (V j),
      ‖iteratedFDeriv ℝ n (ratio (S j)) p‖ ≤ D j n) :
    ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (P : ℕ → ℕ → ℝ≥0),
      (∀ j, ContDiff ℝ (depth j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
      (∀ j, ∀ n ≤ depth j, ∀ w, ‖iteratedFDeriv ℝ n (B j) w‖ ≤ P j n) ∧
      (∀ n, subpower atTop r (fun j => (P j n : ℝ)) 0) ∧
      ∀ j ≥ start, ∀ w ∈ U j,
        ((S j).edge < probePower (S j).probe (amplitude (S j) (projectCoefficients (S j) w)) →
          amplitude (S j) (projectCoefficients (S j) w) ∈ (S j).tube) →
        B j w = (S j).localSymbol (amplitude (S j) (projectCoefficients (S j) w)) := by
  let L j := regularHeatScheduled_meshOrderPrice (S j).modes.d (a j)
  let N j := regularHeatScheduled_meshOrderPrice (S j).modes.d (b j)
  let Q j n := regularHeatScheduled_profilePrice (S j) (L j) (N j) (M j) (D j) n
  have hQ (n : ℕ) : subpower atTop r (fun j => Q j n) 0 :=
    fractionProfile_subpower S L N M D
      (regularHeatScheduled_meshOrderPrice_subpower _ a hRank haSlow)
      (regularHeatScheduled_meshOrderPrice_subpower _ b hRank hbSlow) hMSlow hDSlow n
  have hStage (j : ℕ) :
      ∃ B : MeshSpace (S j).modes → ℝ, ContDiff ℝ (depth j) B ∧ HasCompactSupport B ∧
        (∀ n ≤ depth j, ∀ w, ‖iteratedFDeriv ℝ n B w‖ ≤ max 0 (Q j n)) ∧
        (start ≤ j → ∀ w ∈ U j,
          ((S j).edge < probePower (S j).probe (amplitude (S j) (projectCoefficients (S j) w)) →
            amplitude (S j) (projectCoefficients (S j) w) ∈ (S j).tube) →
          B w = (S j).localSymbol (amplitude (S j) (projectCoefficients (S j) w))) := by
    by_cases hj : start ≤ j
    · have hChart := hRatio j hj
      have hM' := hM j hj
      have hD' := hD j hj
      rw [hV j hj] at hChart hM' hD'
      obtain ⟨B, hB, hComp, hDeriv, hAgree, _⟩ :=
        regularHeatScheduled_symbol_onTube_of_profiles (S j) (hValid j hj) (hU j hj)
          (ha j) (hb j) (depth j) (L j) (N j) (M j) (D j)
          (regularHeatScheduled_meshOrderPrice_nonneg _ (ha j)) (regularHeatScheduled_meshOrderPrice_nonneg _ (hb j))
          (regularHeatScheduled_meshCutoffsThrough (ha j) (depth j)).1
          ((regularHeatScheduled_meshCutoffsThrough (hb j) (depth j)).2 _ (hU j hj))
          (hM₀ j) (hD₀ j) hChart hM' hD'
      exact ⟨B, hB, hComp, fun n hn w => (hDeriv n hn w).trans (le_max_right _ _), fun _ => hAgree⟩
    · exact ⟨0, contDiff_const, HasCompactSupport.zero, fun n _ w => by
        simp only [Pi.zero_def, iteratedFDeriv_fun_zero, norm_zero]
        exact le_max_left _ _, fun h => (hj h).elim⟩
  choose B hB hComp hBounds hAgree using hStage
  let P (j n : ℕ) : ℝ≥0 := ⟨max 0 (Q j n), le_max_left _ _⟩
  refine ⟨B, P, hB, hComp, hBounds, fun n δ hδ => ?_, hAgree⟩
  filter_upwards [hQ n δ hδ] with j hj
  simpa only [sub_zero] using (abs_of_nonneg (P j n).coe_nonneg).trans_le
    ((max_le (abs_nonneg _) (le_abs_self _)).trans hj)

end QG.Scalar.Fields
