import QG.Scalar.Integration.Operations.RegisteredLaunchProbePrice
import QG.Scalar.Integration.Calibration.RegisteredLaunchSlope
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthProbePaid
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockAnnularSlope

/-! The paid probe bank on the exact retained native launch rays. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open Canonical.BH (FittedPath native)
open Canonical.BH.FractionSymbol (Stage probePower)
open QG.Scalar.Fields
open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover
  (clock_ratio_of_support fittedPath_native_low_cut_le native_low_direction_support_norm
    native_low_residual_to_physical_of_probe_energy)
open private tubeRatio_subpower_const tubeRatio_subpower_mul
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The external signed native germ and its stationary residual price on
the original translated fourth-moment integral. The native mesh may retain
the direction up to the probe clearance. -/
def RegisteredNativeLaunchResidual {J : ℝ} {a : Canonical.BH.Pair J} {s : Schedule}
    (P : FittedPath s a) (S : ∀ j, Stage s j) (C D : ℕ → ℝ) : Prop :=
  ∀ i : Bool, ∀ᶠ R : ℝ in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
    ∀ v, Annular v →
      let ρ := ((R ^ (7 + 3 : ℕ))⁻¹)^2 / units.hbar
      (∀ k : Space3, ρ ≤ ‖k‖ → v k = 0) →
      ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
        let y := P.z i R t
        let L := R / r j
        let z := native R j y
        let u := native R j (toEnergy units v)
        let w (τ : ℝ) := z + τ • u
        (∀ k : Space3, ρ / L < ‖k‖ → u k = 0) →
        (∀ l k, ‖k‖ ≤ 4 * (ρ / L) → (S j).probe l k = 0) →
        ∃ E : ℝ → ℝ, (fun τ => P.symbols.energy j (w τ)) =ᶠ[𝓝 0] E ∧
          ∃ d : ℝ, HasDerivAt E d 0 ∧
            |d - deriv (regularEnergyNativeFree (S j) ∘ w) 0| ≤
              (C j * (Real.sqrt (units.hbar * (4 * (ρ / L))) * normAmp u)) / D j *
              (∫ x : Space3, probePower (S j).probe (DS.translate x z)^2)

private theorem probe_clearance_of_heq {n m : ℕ} {p : Fin n → Amp} {q : Fin m → Amp}
    (hCount : n = m) (hProbe : HEq p q) {b : ℝ}
    (hOff : ∀ i k, ‖k‖ ≤ b → q i k = 0) : ∀ i k, ‖k‖ ≤ b → p i k = 0 := by
  subst m
  rw [eq_of_heq hProbe]
  exact hOff

/-- The paid depthwise probe bank clears the actual native directions and
pays their fourth moment. The retained residual on the signed germ therefore
gives the physical order-seven launch rows on every contributing dyad. -/
theorem registeredRetainedLaunchRows {J : ℝ} {a : Canonical.BH.Pair J} {base s : Schedule}
    {U : Stage base 0} (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a U m)
    (P : FittedPath s a) (S : ∀ j, Stage s j)
    (hMatch : ∀ᶠ j in atTop, (F (s.m j)).stageMatches (S j))
    (hPaid : ∀ᶠ j in atTop,
      registeredLaunchProbeCost (F (s.m j)).template ≤ r j ^ ScheduleInputs.exponent (s.m j))
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 0 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (C D : ℕ → ℝ) (hPrice : ∀ᶠ j in atTop, 0 ≤ C j ∧ 0 < D j)
    (hSlow : subpower atTop r (fun j => C j / D j) 0)
    (hNative : RegisteredNativeLaunchResidual P S C D)
    (hUnit : ∀ i : Bool, ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R),
      ∀ j, R * e₀ (P.z i R t) ∈ tsupport (s.χ j) →
        |(r j / R) * P.symbols.energy j (native R j (P.z i R t)) - 1| ≤ e₀ (P.z i R t)) :
    RegisteredLaunchRows P := by
  let budget (j : ℕ) := registeredLaunchProbeCost (F (s.m j)).template
  have hBudget : subpower atTop r budget 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s budget (hPaid.mono fun j hj =>
      ⟨registeredLaunchProbeCost_nonneg _, hj⟩)
  obtain ⟨b, hb, hFloor⟩ := launchCentres_clock_energy_floor P
  let B := (2 / b) * Real.sqrt (2 / b)
  let price (j : ℕ) := 2 * (C j / D j) * budget j * B
  have hPriceSlow : subpower atTop r price 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_mul
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hSlow) hBudget)
      (tubeRatio_subpower_const B)
  have hStagePrice : ∀ᶠ j in atTop, budget j ≤ r j ∧ price j ≤ r j := by
    filter_upwards [hBudget 1 zero_lt_one, hPriceSlow 1 zero_lt_one] with j hB hP
    simp only [zero_add, Real.rpow_one] at hB hP
    exact ⟨(le_abs_self _).trans hB, (le_abs_self _).trans hP⟩
  have hb' : 0 < 2 / b := div_pos (by norm_num) hb
  have hStages := PhysicalNumberWindow.relevant_stage_eventually hb'
    (hMatch.and (hStagePrice.and hPrice))
  intro i
  filter_upwards [hFloor, hStages, hNative i, hUnit i, fittedPath_activation_xNorm_le P 0 hCost i,
    fittedPath_native_low_cut_le P hCost (b := 1) zero_lt_one 4 i,
    fittedPath_native_low_cut_le P hCost (b := 1 / 2) (by norm_num) 7 i,
    eventually_ge_atTop (648 : ℝ)] with R hFloorR hStagesR hNativeR hUnitR hNorm hCut₄ hCut₇
    hLarge t ht v hv hLow j hj
  let y := P.z i R t
  let L := R / r j
  let ρ := ((R ^ (7 + 3 : ℕ))⁻¹)^2 / units.hbar
  have hR : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 648).trans hLarge
  have hR₀ := zero_lt_one.trans_le hR
  have hrj : 0 < r j := by unfold r; positivity
  have hρ : 0 ≤ ρ := div_nonneg (sq_nonneg _) units.quantum.le
  obtain ⟨hy, hyA, hyb⟩ := hFloorR y ⟨i, t, ht, Or.inl rfl⟩
  have hRatio := (clock_ratio_of_support hR₀ hj hb hyb).1
  have hLive : R / (2 / b) ≤ r j := by
    apply (div_le_iff₀ hb').2
    simpa only [mul_comm] using (div_le_iff₀ hrj).1 hRatio
  obtain ⟨hMatchj, ⟨hBudgetj, hPricej⟩, hC, hD⟩ := hStagesR j hLive
  obtain ⟨δ, hδ, K, hK, hδPrice, hKPrice, hOff, hMoment⟩ :=
    registeredLaunchProbeCost_spec (F (s.m j)).template
  have hNativeOff := probe_clearance_of_heq hMatchj.1 hMatchj.2.1 hOff
  have hEnergy : e₀ y ≤ 81 * R^2 := by
    have hNormY : normAmp y ≤ 9 * R := by
      simpa only [y, xNorm_zero_eq_normAmp] using hNorm t ht
    calc
      e₀ y = normAmp y^2 := rfl
      _ ≤ (9 * R)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNormY 2
      _ = _ := by ring
  have hDyad : r j ≤ 162 * R^3 := by
    calc
      _ ≤ 2 * (R * e₀ y) := by linarith only [((s.support j).2.1 hj).1]
      _ ≤ 2 * (R * (81 * R^2)) := by gcongr
      _ = _ := by ring
  have hCut : ρ / L ≤ (R^6)⁻¹ := by
    let ρ₄ := ((R ^ (4 + 3 : ℕ))⁻¹)^2 / units.hbar
    have hEq : ρ = (R^6)⁻¹ * ρ₄ := by
      dsimp only [ρ, ρ₄]
      rw [show R^(7 + 3 : ℕ) = R^(4 + 3 : ℕ) * R^3 by exact pow_add R 7 3,
        mul_inv, mul_pow, show ((R^3)⁻¹)^2 = (R^6)⁻¹ by rw [inv_pow, ← pow_mul]]
      ring
    rw [hEq, mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (hCut₄ t ht j hj)
  have hClearance : 4 * (ρ / L) ≤ δ := by
    have hδBound : δ⁻¹ ≤ 162 * R^3 := (hδPrice.trans hBudgetj).trans hDyad
    have hProduct : 4 * (ρ / L) * δ⁻¹ ≤ 1 := by
      calc
        _ ≤ 4 * (R^6)⁻¹ * (162 * R^3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCut (by norm_num)) hδBound
            (inv_nonneg.mpr hδ.le) (by positivity)
        _ = (648 : ℝ) / R^3 := by field_simp; ring
        _ ≤ 1 := (div_le_iff₀ (pow_pos hR₀ 3)).2
          (by simpa only [one_mul] using hLarge.trans (le_self_pow₀ hR (by decide : 3 ≠ 0)))
    rw [← inv_inv δ, ← one_div]
    exact (le_div_iff₀ (inv_pos.mpr hδ)).2 hProduct
  have hProbe (l : Fin (S j).count) (k : Space3) (hk : ‖k‖ ≤ 4 * (ρ / L)) :
      (S j).probe l k = 0 := hNativeOff l k (hk.trans hClearance)
  have hTap : ρ / L ≤ s.band j / 2 := by
    have hBand : 1 ≤ s.band j :=
      (le_add_of_nonneg_right (Real.log_nonneg (one_le_pow₀ (by norm_num)))).trans (s.aperture j)
    exact (hCut₇ t ht j hj).trans (div_le_div_of_nonneg_right hBand (by norm_num))
  have hMoment' :
      (∫ x : Space3, probePower (S j).probe (DS.translate x (native R j y))^2) ≤
        K * L^2 * normAmp y^4 := by
    rw [(F (s.m j)).matches_probePower hMatchj]
    exact hMoment hR₀ j hy
  have hSupport := (native_low_direction_support_norm hR₀ j hv.1 hLow).1
  obtain ⟨E, hSigned, d, hd, hResidual⟩ := hNativeR t ht v hv hLow j hj hSupport hProbe
  obtain ⟨g, hg, hBound⟩ := native_low_residual_to_physical_of_probe_energy
    (S j) P.symbols hR₀ hyA hv.1 hρ hLow hTap hb hyb hj hK hC hD
    (hd.congr_of_eventuallyEq hSigned) hResidual hMoment'
  refine ⟨g, hg, hBound.trans ?_, hUnitR t ht j hj⟩
  have hSqrt : Real.sqrt (units.hbar * ρ) = (R ^ (7 + 3 : ℕ))⁻¹ := by
    rw [show units.hbar * ρ = ((R ^ (7 + 3 : ℕ))⁻¹)^2 by
      dsimp only [ρ]; field_simp [units.quantum.ne'], Real.sqrt_sq (by positivity)]
  have hCoeff : 2 * C j / D j * K * B ≤ r j := by
    apply le_trans _ hPricej
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hKPrice : K ≤ budget j) (by positivity : 0 ≤ 2 * (C j / D j)))
      (by dsimp [B]; positivity)
  change (2 * C j / D j * K * B * normAmp y^4) * Real.sqrt (units.hbar * ρ) * normAmp v ≤ _
  rw [hSqrt]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoeff (by positivity)) (by positivity)) (Real.sqrt_nonneg _)

end QG.Scalar.Integration
