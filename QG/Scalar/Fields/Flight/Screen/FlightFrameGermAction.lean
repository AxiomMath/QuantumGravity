import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbol

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations Filter MeasureTheory
open scoped ContDiff SchwartzMap

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)

open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

theorem flight_frame_germ_action (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (k : ℕ) {c : ℝ} (hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ M ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (g : Component → Env),
    (∀ b q, schwartzSeminormFamily ℝ Space3 ℂ q (g b) ≤ S q) →
    ∀ (F D : Phase → ℂ) (G : Component → Component → Phase → ℂ),
    PilotGrazingSymbolBounds l c k 2 m T F →
    PilotGrazingSymbolBounds l c k 2 m T D →
    (∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b)) →
    F =ᶠ[nhds 0] D → ∀ a X,
      (1+‖X‖)^3 * ‖pilotGrazingEnvelopeAction l F G g a X -
        pilotGrazingEnvelopeAction l D G g a X‖ ≤ M * (l⁻¹)^(k+1) := by
  obtain ⟨C, hC, hBound⟩ := pilotGrazingScaledSymbol_bound S hS 2 k 3 le_rfl hc m T hT
  refine ⟨C+C, add_nonneg hC hC, ?_⟩
  intro l hl g hg F D G hF hD hG hGerm a X
  let P (H : Phase → ℂ) (z : Space3) := pilotGrazingScaledSymbol l 2 H (X,z)
  let Q (z : Space3) := pilotGrazingScaledSymbol l 0 (G a a) (X,z)
  let E (H : Phase → ℂ) (z : Space3) :=
    P H z - pilotGrazingTaylor (pilotGrazingScaledSymbol l 2 H) (2+k) (X,z)
  let A (H : Space3 → ℂ) :=
    faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ H (faceFlatComplexFourier (g a))) (-X)
  have hTaylor : pilotGrazingTaylor (pilotGrazingScaledSymbol l 2 F) (2+k) =
      pilotGrazingTaylor (pilotGrazingScaledSymbol l 2 D) (2+k) := by
    funext z
    unfold pilotGrazingTaylor
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pilotGrazingScaledSymbol_iteratedFDeriv l 2 n F hF.1,
      pilotGrazingScaledSymbol_iteratedFDeriv l 2 n D hD.1, smul_zero,
      (hGerm.iteratedFDeriv ℝ n).eq_of_nhds]
  have hGrowth {d : ℕ} {H : Phase → ℂ} (hH : PilotGrazingSymbolBounds l c k d m T H) :
      H.HasTemperateGrowth := grazingIntegrated_temperate hl hT H hH
  have hSlice : (fun z : Space3 => (X,z)).HasTemperateGrowth := by
    have h := (Function.HasTemperateGrowth.const (X,(0 : Space3))).add
      (ContinuousLinearMap.inr ℝ Space3 Space3).hasTemperateGrowth
    change Function.HasTemperateGrowth
      (fun z : Space3 => (X,(0 : Space3)) + ContinuousLinearMap.inr ℝ Space3 Space3 z) at h
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
  have hScaled {d : ℕ} {H : Phase → ℂ} (hH : PilotGrazingSymbolBounds l c k d m T H) :
      (fun z : Space3 => pilotGrazingScaledSymbol l d H (X,z)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (l^d)).smul
      ((hGrowth hH).comp ((Function.HasTemperateGrowth.const l⁻¹).smul hSlice))
  have hQ : Q.HasTemperateGrowth := hScaled (hG a a)
  have hFResidual := hBound hl (g a) (hg a) F hF.1 hF.2.1 hF.2.2 X
  have hDResidual := hBound hl (g a) (hg a) D hD.1 hD.2.1 hD.2.2 X
  have hSub {B B' : Space3 → ℂ} (hB : B.HasTemperateGrowth) (hB' : B'.HasTemperateGrowth) :
      A (B - B') = A B - A B' := by
    dsimp only [A]
    rw [SchwartzMap.smulLeftCLM_sub hB hB']
    simp only [sub_apply, faceFlatComplexFourier, ← FourierTransform.fourierCLM_apply (R := ℝ) (E := Env),
      map_sub, smul_sub]
  have hDiff : pilotGrazingEnvelopeAction l F G g a X - pilotGrazingEnvelopeAction l D G g a X =
      A (E F) - A (E D) := by
    unfold pilotGrazingEnvelopeAction
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · simp only [ite_true]
      change A (P F + Q) - A (P D + Q) = A (E F) - A (E D)
      rw [← hSub ((hScaled hF).add hQ) ((hScaled hD).add hQ),
        ← hSub hFResidual.1 hDResidual.1]
      apply congrArg A
      funext z
      change (P F z + Q z) - (P D z + Q z) = E F z - E D z
      simp only [E, hTaylor]
      abel
    · intro b _ hba
      simp [Ne.symm hba]
    · simp
  rw [hDiff]
  calc
    _ ≤ (1+‖X‖)^3 * (‖A (E F)‖ + ‖A (E D)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (C+C) * (l⁻¹)^(k+1) := by
      rw [mul_add, add_mul]
      exact add_le_add hFResidual.2 hDResidual.2

end QG.Scalar.Fields
