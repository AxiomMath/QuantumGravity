import QG.Scalar.Integration.Calibration.RegisteredFractionInstallation
import QG.Scalar.Fields.Energy.Preparation.RegularFractionCompactSymbol

/-! Bound the support of the scheduled compact fraction symbol before launch. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open QG.Scalar.Fields QG.Scalar.Geometry NativeAntiWickCoherent
open private regularHeatScheduled_meshOrderPrice_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularFractionCompactSymbol
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_sum
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

/-- Clip the original mesh symbol about the supplied occupation ball at
every live stage. The unit collar pays the depth derivatives, and setting
the other stages to zero gives the second derivative bound on all stages. -/
theorem lineFraction_clip {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}
    (V : RegisteredFractionInstallation a s) (K : ℕ → ℝ)
    (hK₀ : ∀ j, 0 ≤ K j) (hK : subpower atTop r (fun j => K j + 1) 0)
    (B : ∀ j, MeshSpace (V.stage j).modes → ℝ) (D : ℕ → ℕ → ℝ≥0)
    (smooth : ∀ j, ContDiff ℝ (s.m j) (B j))
    (bound : ∀ j, ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (B j) w‖ ≤ D j k)
    (slow : ∀ k, subpower atTop r (fun j => (D j k : ℝ)) 0) :
    ∃ (Y : ∀ j, MeshSpace (V.stage j).modes → ℝ) (price : ℕ → ℕ → ℝ≥0),
      (∀ j, ContDiff ℝ (s.m j) (Y j)) ∧
      (∀ j, HasCompactSupport (Y j)) ∧
      (∀ j, ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (Y j) w‖ ≤ price j k) ∧
      (∀ k, subpower atTop r (fun j => (price j k : ℝ)) 0) ∧
      (∀ j, ContDiff ℝ 2 (Y j)) ∧
      (∀ j w, ‖iteratedFDeriv ℝ 2 (Y j) w‖ ≤ price j 2) ∧
      (∀ j, tsupport (Y j) ⊆ closedBall 0 (K j + 7)) ∧
      subpower atTop r (fun j => K j + 7) 0 ∧
      ∀ j ≥ s.floor, EqOn (Y j) (B j) (closedBall 0 (K j + 2)) := by
  let L (j : ℕ) := regularHeatScheduled_meshOrderPrice (V.stage j).modes.d 1
  let Q (j k : ℕ) := regularHeatCutoffExtensionBound (L j) (fun i => (D j i : ℝ)) k
  have hL₀ (j i : ℕ) : 0 ≤ L j i :=
    regularHeatScheduled_meshOrderPrice_nonneg _ (by norm_num) i
  have hQ₀ (j k : ℕ) : 0 ≤ Q j k := by
    unfold Q regularHeatCutoffExtensionBound
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL₀ j i)) (D j (k - i)).coe_nonneg
  have hL (i : ℕ) : subpower atTop r (fun j => L j i) 0 :=
    regularHeatScheduled_meshOrderPrice_subpower _ (fun _ => 1) V.rank
      (by simpa only [inv_one] using tubeRatio_subpower_const 1) i
  have hQ (k : ℕ) : subpower atTop r (fun j => Q j k) 0 := by
    unfold Q regularHeatCutoffExtensionBound
    exact tubeRatio_subpower_sum _ fun i _ =>
      tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const _) (hL i))
        (slow (k - i))
  have hStage (j : ℕ) :
      ∃ F : MeshSpace (V.stage j).modes → ℝ, ContDiff ℝ (s.m j) F ∧ HasCompactSupport F ∧
        tsupport F ⊆ closedBall 0 (K j + 7) ∧
        EqOn F (B j) (closedBall 0 (K j + 2)) ∧
        ∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k F w‖ ≤ Q j k := by
    let U := closedBall (0 : MeshSpace (V.stage j).modes) (K j + 2)
    have hOne : (0 : ℝ) < 1 := by norm_num
    obtain ⟨χ, hχ, hχc, hχs, hχEq, hχD⟩ :=
      (regularHeatScheduled_meshCutoffsThrough (d := (V.stage j).modes.d) hOne (s.m j)).2 U
        (isCompact_closedBall _ _)
    obtain ⟨F, hF, hComp, hSupport, hEq, _, hDeriv⟩ :=
      regularHeatCutoff_extension_of_profile hOne hχ hχc hχs hχEq
        (L j) (hL₀ j) hχD (smooth j).contDiffOn (fun i => (D j i : ℝ))
        (fun i => (D j i).coe_nonneg) (fun k hk w _ => bound j k hk w)
    have hOuter : cthickening (3 * (1 : ℝ)) U ⊆ closedBall 0 (K j + 7) := by
      dsimp only [U]
      rw [cthickening_closedBall (by norm_num)
        (add_nonneg (hK₀ j) (by norm_num : (0 : ℝ) ≤ 2))]
      exact closedBall_subset_closedBall (by linarith)
    exact ⟨F, hF, hComp, hSupport.trans hOuter, hEq.mono (self_subset_cthickening _), hDeriv⟩
  choose symbol hSmooth hCompact hSupport hEq hBound using hStage
  let Y (j : ℕ) : MeshSpace (V.stage j).modes → ℝ :=
    if s.floor ≤ j then symbol j else 0
  have hY (j : ℕ) :
      ContDiff ℝ (s.m j) (Y j) ∧ HasCompactSupport (Y j) ∧
      (∀ k ≤ s.m j, ∀ w, ‖iteratedFDeriv ℝ k (Y j) w‖ ≤ Q j k) ∧
      ContDiff ℝ 2 (Y j) ∧ (∀ w, ‖iteratedFDeriv ℝ 2 (Y j) w‖ ≤ Q j 2) ∧
      tsupport (Y j) ⊆ closedBall 0 (K j + 7) := by
    by_cases hj : s.floor ≤ j
    · rw [show Y j = symbol j from ite_eq_left hj]
      have hDepth := V.depth j hj
      exact ⟨hSmooth j, hCompact j, hBound j, (hSmooth j).of_le (by exact_mod_cast hDepth),
        hBound j 2 hDepth, hSupport j⟩
    · rw [show Y j = 0 from ite_eq_right hj]
      have hZero (k : ℕ) (w : MeshSpace (V.stage j).modes) :
          ‖iteratedFDeriv ℝ k (0 : MeshSpace (V.stage j).modes → ℝ) w‖ ≤ Q j k := by
        simpa only [Pi.zero_def, iteratedFDeriv_fun_zero, norm_zero] using hQ₀ j k
      exact ⟨contDiff_const, HasCompactSupport.zero, fun k _ w => hZero k w,
        contDiff_const, hZero 2, by simp⟩
  have hRadius : subpower atTop r (fun j => K j + 7) 0 := by
    simpa only [add_assoc, show (1 : ℝ) + 6 = 7 by norm_num] using
      tubeRatio_subpower_add hK (tubeRatio_subpower_const 6)
  refine ⟨Y, fun j k => ⟨Q j k, hQ₀ j k⟩, fun j => (hY j).1, fun j => (hY j).2.1,
    fun j => (hY j).2.2.1, hQ, fun j => (hY j).2.2.2.1, fun j => (hY j).2.2.2.2.1,
    fun j => (hY j).2.2.2.2.2, hRadius, ?_⟩
  intro j hj
  rw [show Y j = symbol j from ite_eq_left hj]
  exact hEq j

end QG.Scalar.Integration.RegisteredClockBlocks
