import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubic
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadGraph
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadScaleCore
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation

/-! The uncontracted term after Wick translation, on a full scaled energy
graph. Uniformity of the incident estimate permits the reference limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c)

theorem broad_cubic_pure :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) {R : ℝ} (hR : 1 ≤ R),
      ∀ i, idealColourCutRadius w i ≤ L^(102/100:ℝ) →
      let E := (completedSectors.fock c.hbar).energy
      ∀ v : movingEnergyCore E,
        ‖newtonCubicShell C w i (newtonCubicScaled c hL v)‖ ≤
          L^(-97/100:ℝ)*R^(3/2:ℝ)*‖movingCorePower E 3 (broadCoreScale c hR v)‖ := by
  obtain ⟨K,hK,cap⟩ := broad_arbitrary_cap C (ramp c) w (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2
  obtain ⟨B,hB,graph⟩ := broad_cubic_graph (completedSectors.fock c.hbar).energy
  obtain ⟨V,hV,limit⟩ := newton_cubic_reference C w
  filter_upwards [broad_near_price c K hK,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop B] with L price hLarge
  intro hL R hR i hi E v
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_lt_one.trans_le hR
  have hRatio : 0 < L/R := div_pos hL₀ hR₀
  let u := broadCoreScale c hR v
  let W := completedSectors.scaling (L/R)
  have hu : W u.1 = (newtonCubicScaled c hL v).1 := by
    change W (completedSectors.scaling R v.1) = completedSectors.scaling L v.1
    unfold W
    rw [completedSectors.scaling_compose hRatio hR₀, div_mul_cancel₀ _ hR₀.ne']
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  let z := movingCorePower E 3 u
  have hz : Graph (E.power 3) u.1 z := by
    simpa only [Nat.cast_ofNat] using movingCorePower_graph E 3 u
  have hN := powerExpansive hE (by norm_num : (0:ℝ) ≤ 3) hz
  apply le_of_tendsto (limit i (newtonCubicScaled c hL v)).norm
  refine Eventually.of_forall fun n => ?_
  let T := idealColourCutShell w completedSectors i (V n i)
  let d := (2*w.C₁+1)*((n:ℝ)+1)
  have hd : 0 ≤ d := by
    have h₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
    unfold d
    positivity
  have hCap (A : ℝ) (hA : 1 ≤ A) (x : completedHilbert.E) (hx : E.P (Iic A) x = x) :
      ‖(T.comp (unitaryOp W)) x‖ ≤ L^(-98/100:ℝ)*R^(3/2:ℝ)*A^(3/2:ℝ)*‖x‖ := by
    have hAR := one_le_mul_of_one_le_of_one_le hR hA
    have hScale := rareReturn_reached_comoving_cap (x := base c) completedSectors rfl
      hRatio A (W x)
    change W (E.P (Iic A) (W.symm (W x))) = E.P (Iic (A/(L/R))) (W x) at hScale
    rw [W.symm_apply_apply,hx,div_div_eq_mul_div,mul_comm A] at hScale
    have hHigh := broad_high_of_total (x := base c) (h := 0) hScale.symm
    have hBound := cap hd (div_nonneg (zero_le_one.trans hAR) hL₀.le) i _ _
      (idealColourCut_reference_bounded w d i) _ (hV n i)
      (idealColourCut_edge_pos w i) hHigh
    have hPrice := price (idealColourCut_radius_one w i) hi (w.stage i).1 (w.stage i).2 hAR
    rw [Real.mul_rpow hR₀.le (zero_le_one.trans hA),← mul_assoc] at hPrice
    exact hBound.trans (mul_le_mul hPrice (W.norm_map x).le (norm_nonneg _)
      (by positivity [zero_lt_one.trans_le hA]))
  have hCost := graph (T.comp (unitaryOp W)) (by positivity) hCap (R := 1) le_rfl hN
    ⟨z,hz,by simp⟩
  have hRate : B*L^(-98/100:ℝ) ≤ L^(-97/100:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL₀.le _)).trans_eq ?_
    rw [← Real.rpow_add hL₀]
    norm_num
  change ‖T (newtonCubicScaled c hL v).1‖ ≤ _
  rw [← hu]
  rw [Real.one_rpow,mul_one,← mul_assoc] at hCost
  exact hCost.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hRate (Real.rpow_nonneg hR₀.le _)) (norm_nonneg _))

end QG.Scalar.Dynamics.Radiation
