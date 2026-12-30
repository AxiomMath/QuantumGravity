import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeriesAction
import QG.Scalar.Fields.Flight.Columns.FlightFrameRowAction

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry MeasureTheory
open scoped SchwartzMap

set_option autoImplicit false

open private grazingIntegrated_temperate from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
open private faceFlatComplexFourier_eq_grazing from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFourier

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Phase" => Space3 × Space3

theorem flight_frame_time_scalar {l : ℝ} (hl : 1 ≤ l) {y p : Space3}
    {g f : Env} (hf : ∀ z, faceFlatComplexFourier f z =
      (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-z) y *
        faceFlatComplexFourier g (l⁻¹ • (z - l^2 • p)))
    {F : Phase → ℂ} {k : ℕ} {T : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n)
    (hF : PilotGrazingSymbolBounds l 1 k 0 0 T F)
    {A : FourierLp →L[ℂ] FourierLp}
    (hA : FlightFrameLeftAction (fun x z => F (x-y,(l^2)⁻¹ • z-p)) A) :
    ∃ w : Env, (∀ z, let X := l • (z-y)
      w z = ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
        faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Space3 => F (l⁻¹ • (X,ξ))) (faceFlatComplexFourier g)) (-X)) ∧
      (faceFlatComplexFourier w).toLp 2 volume = A ((faceFlatComplexFourier f).toLp 2 volume) := by
  let S (i : ℕ × ℕ) := schwartzSeminormFamily ℝ Space3 ℂ i g
  have hS (i : ℕ × ℕ) : 0 ≤ S i := apply_nonneg _ _
  obtain ⟨_, _, hSchwartz⟩ :=
    pilotGrazingSymbolSchwartz k (by norm_num : 0 < (1 : ℝ)) 0 T hT S hS
  obtain ⟨H, _, hH⟩ := hSchwartz hl F hF g (fun _ => le_rfl)
  have hlPos : 0 < l := zero_lt_one.trans_le hl
  let a (x : Fin 3 → ℝ) := H (WithLp.toLp 2 x)
  obtain ⟨w, hw, _⟩ := pilotGrazingWave_fourier hlPos y (l^2 • p) a H (fun _ => rfl)
  have hValue (z : Space3) :
      w z = ((l * Real.sqrt l : ℝ) : ℂ) * grazingCarrierPhase (l^2 • p) (z-y) *
        faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ
          (fun ξ : Space3 => pilotGrazingScaledSymbol l 0 F (l • (z-y),ξ))
          (faceFlatComplexFourier g)) (-(l • (z-y))) := by
    rw [hw, pilotGrazingWave]
    change _ * _ * H (l • (z-y)) = _
    rw [hH]
  refine ⟨w, fun z => ?_, ?_⟩
  · simpa only [pilotGrazingScaledSymbol, pow_zero, one_smul] using hValue z
  have hGrowth : F.HasTemperateGrowth := grazingIntegrated_temperate hl hT F hF
  let row (i : Component) : Env := if i = sc then f else 0
  have hFourierZero : faceFlatComplexFourier (0 : Env) = 0 := by
    rw [faceFlatComplexFourier_eq_grazing, map_zero]
  have hRow (x : Space3) : w x = pilotGrazingLeftRow l y p (fun _ => F) row x := by
    unfold pilotGrazingLeftRow
    rw [Finset.sum_eq_single sc]
    · simpa only [row, ite_eq_left rfl] using
        (hValue x).trans (pilotGrazingSymbolScale hlPos y p g f hf F hGrowth x).symm
    · intro i _ hi
      simp only [row, ite_eq_right hi, hFourierZero, map_zero, zero_apply]
    · simp
  rw [flight_frame_row_action hRow (fun _ => hGrowth) (A := fun _ => A) (fun _ => hA)]
  rw [Finset.sum_eq_single sc]
  · simp only [row, ite_eq_left rfl]
  · intro i _ hi
    simp only [row, ite_eq_right hi, hFourierZero, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_zero]
  · simp

end QG.Scalar.Fields
