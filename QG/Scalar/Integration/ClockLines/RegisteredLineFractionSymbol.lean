import QG.Scalar.Integration.ClockLines.RegisteredLineFractionCover
import QG.Scalar.Fields.Energy.Preparation.RegularFractionDepthPrices

/-! The scheduled compact fraction symbol on the path-independent occupation cover. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Canonical.BH.FractionSymbol
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Fields QG.Scalar.Geometry
  NativeAntiWickCoherent NativeAperture NativeCoefficientPlacedCover
  NativeMeshInputSymbol NativeRadialRatio
open private fraction_probe_sum_eq from QG.Scalar.Fields.Energy.Preparation.RegularFractionDepthPrices
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private tubeRatio_subpower_add
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Choose the chart width and its price before the schedule. The installed
paid banks then give a compact fraction symbol on the entire occupation cover. -/
theorem lineFractionCover_symbol {J : ℝ} (a : Canonical.BH.Pair J) :
    ∃ ε : ℕ → Bool → ℝ, ∃ W : ℕ → ℝ,
      (∀ n i, 0 < ε n i ∧ ((ε n i)⁻¹) ^ (2 : ℕ) ≤ W n) ∧ (∀ n, 0 ≤ W n) ∧
      ∀ {s base : Schedule} {T : Stage base 0}
        (G : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a T m)
        (S : ∀ j, Stage s j) (R₀ : ℝ), 0 < R₀ → ∀ Q : ℕ → ℝ,
      (∀ j, (G (s.m j)).stageMatches (S j)) →
      (∀ᶠ j in atTop, regularFraction_depthBankCost a (G (s.m j)).template (s.m j) ≤
        min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) →
      (∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes) →
      (∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
        (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j))) →
      (∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) →
      ∀ (H l : ℕ → ℝ),
      (∀ᶠ j in atTop, 0 ≤ H j ∧ 0 < l j) →
      subpower atTop r H 0 → subpower atTop r (fun j => (l j)⁻¹) 0 →
      (∀ᶠ j in atTop, (S j).valid ∧
        ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
          (a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2 ∈
            regularHeatScheduledTubeSlab a (s.m j) γ.val.2.1 ∧
          ∀ p ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference a γ)
              (s.band j) (1 / s.band j ^ (8 : ℕ)),
            amplitude (S j) p ∈ (S j).tube ∧ l j ≤ aperture (S j) p ∧
            Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
              closedBall (0 : Space3) (H j + s.band j) ∧
            xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units (datum (S j) p)) -
              referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) →
      ∃ (B : ∀ j, MeshSpace (S j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0),
        (∀ j, ContDiff ℝ (s.m j) (B j)) ∧ (∀ j, HasCompactSupport (B j)) ∧
        (∀ j, ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (B j) w‖ ≤ D j k) ∧
        (∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) ∧
        ∀ᶠ j in atTop, ∀ w ∈ lineFractionCover a (S j) R₀ (Q j),
          B j w = (S j).localSymbol (amplitude (S j) (projectCoefficients (S j) w)) := by
  obtain ⟨ε, W, hWidth, hW, hSymbol⟩ := regularFraction_compact_symbol_of_stage_prices a
  refine ⟨ε, W, hWidth, hW, ?_⟩
  intro s base T G S R₀ hR₀ Q hBank hPaid hModes hCost hWpaid H l hMargin hH hL hAdmit
  let T' j := (G (s.m j)).template
  let C j := (regularHeatScheduledTube_template_cutoff_price (T' j) (s.m j + 1)).choose
  let bankCost j := regularFraction_depthBankCost a (T' j) (s.m j)
  have hCut j := (regularHeatScheduledTube_template_cutoff_price (T' j) (s.m j + 1)).choose_spec
  have hBankPrices j : C j ≤ bankCost j / 2 ∧
      (∑ i, normAmp ((T' j).probe i)) ≤ bankCost j / 2 := by
    simp only [bankCost, regularFraction_depthBankCost,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))⟩
  have hHalf : ∀ᶠ j in atTop, bankCost j / 2 ≤ r j ^ ScheduleInputs.exponent (s.m j) := by
    filter_upwards [hPaid] with j hj
    exact (div_le_div_of_nonneg_right (hj.trans (min_le_left _ _)) (by norm_num)).trans
      (div_le_self (Real.rpow_nonneg (by unfold r; positivity) _) (by norm_num))
  have hCS : subpower atTop r C 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s C (hHalf.mono fun j hj =>
      ⟨zero_le_one.trans (hCut j).1, (hBankPrices j).1.trans hj⟩)
  have hProbe : subpower atTop r (fun j => ∑ i, normAmp ((S j).probe i)) 0 := by
    apply regularHeatScheduledTube_subpower_of_paid_depth s
    filter_upwards [hHalf] with j hj
    rw [fraction_probe_sum_eq (hBank j).1 (hBank j).2.1]
    exact ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, (hBankPrices j).2.trans hj⟩
  have hCut' n : ∀ᶠ j in atTop, 1 ≤ C j ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ u : Fin (S j).count → ℂ,
        ‖iteratedFDeriv ℝ k (fun v : Fin (S j).count → ℂ =>
          (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C j := by
    filter_upwards [((s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop (n : ℝ))]
      with j hj
    have hDepth : n ≤ s.m j := by exact_mod_cast hj
    exact ⟨(hCut j).1, fun k hk hkn =>
      ((hCut j).2 (S j) (hBank j).1 (hBank j).2.2.2).1 k hk (by omega)⟩
  have hMult j k (hk : k ≤ s.m j) :=
    ((hCut j).2 (S j) (hBank j).1 (hBank j).2.2.2).2 k (by omega)
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    apply tubeRatio_subpower_of_paid_le (regularHeatScheduledTube_rank_subpower s)
    filter_upwards [hModes] with j hj
    exact ⟨Nat.cast_nonneg _, by rw [hj]⟩
  let U j := lineFractionCover a (S j) R₀ (Q j)
  let ρ j := 1 / s.band j ^ (8 : ℕ)
  let σ j := ρ j / (16 * (((S j).modes.d : ℝ) + 1))
  have hσ j : 0 < σ j := (lineFractionCover_active_collar a (S j) hR₀ (Q j)).1
  have hσSlow : subpower atTop r (fun j => (σ j)⁻¹) 0 :=
    regularHeatScheduledTube_inverse_eighth_collar_subpower S hRank
  have hBand := s.slow s.band (by simp)
  obtain ⟨start, hStart⟩ := eventually_atTop.mp hAdmit
  obtain ⟨B, D, hSmooth, hSupport, hDeriv, hPrice, hAgree⟩ :=
    hSymbol S hR₀ U σ σ s.band ρ H l hProbe (fun _ => C) (fun j _ => C j)
      (fun _ => hCS) hCut' (fun j _ => zero_le_one.trans (hCut j).1) (fun _ => hCS)
      hMult hModes (hCost.mono fun _ h => referenceActivationCost_mono h (min_le_left _ _))
      hWpaid (Eventually.of_forall fun j => by simp [ρ])
      (hMargin.mono fun j h => ⟨add_nonneg h.1 (hBand.2.2 j).le, h.2⟩)
      (tubeRatio_subpower_add hH hBand.2.1) hL hσ hσ hσSlow hσSlow start
      (fun j hj => (hStart j hj).1)
      (fun j _ => lineFractionCover_compact a (S j) R₀ (Q j))
      (fun j _ => (lineFractionCover_active_collar a (S j) hR₀ (Q j)).2)
      (fun j hj => (hStart j hj).2)
  exact ⟨B, D, hSmooth, hSupport, hDeriv, hPrice,
    (eventually_ge_atTop start).mono fun j hj => hAgree j hj⟩

end QG.Scalar.Integration.RegisteredClockBlocks
