import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedLadderCoherent

/-! Vacuum displacement and annihilation estimates with an arbitrary spectator. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open private coherent_vacuum_distance from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The lifted Weyl displacement has the vacuum norm bound and its
normalized annihilation difference quotient converges strongly to zero. -/
theorem stationCountVacuum {H K L : Hilbert} (S : Sectors H) (J : Split H K L)
    {f : Amp} (hf : Amplitude f) (w : K.E) :
    let v := J.pair S.vac w
    let W := fun g => J.left.pull (unitaryOp (S.displacement g))
    (∀ t : ℝ, ‖W (t • f) v - v‖ ≤ normAmp f * ‖w‖ * |t|) ∧
    Tendsto (fun t : ℝ => t⁻¹ • ((-1/2:ℂ) •
      ((W (t • f) v - v) + Complex.I • (W (t • (Complex.I • f)) v - v))))
      (𝓝[≠] 0) (𝓝 0) := by
  intro v W
  let P := pairWith J w
  have hDiff (g : Amp) : W g v - v = P (S.displacement g S.vac - S.vac) := by
    rw [show W g v = J.pair (S.displacement g S.vac) w from J.first _ _ _, map_sub]
    rfl
  constructor
  · intro t
    rw [hDiff, show ∀ u, ‖P u‖ = ‖u‖ * ‖w‖ from fun u => pairNorm J u w]
    calc
      _ ≤ normAmp (t • f) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (coherent_vacuum_distance S (amplitude_smul (t : ℂ) hf)) (norm_nonneg w)
      _ = _ := by rw [normAmp_real_smul t hf]; ring
  obtain ⟨D⟩ := QG.Scalar.Laboratory.oneDateLadder_exists S hf
  obtain ⟨b, hGraph, _⟩ := QG.Scalar.Laboratory.oneDateLadder_coherent hf zero_amplitude D
  obtain ⟨x, y, hx, hy, hRow, _⟩ := hGraph
  have hxLimit :
      Tendsto (fun t : ℝ => t⁻¹ • (S.displacement (t • f) S.vac - S.vac))
        (𝓝[≠] 0) (𝓝 (Complex.I • x)) := by
    simpa only [zero_add, zero_smul, S.displacement_zero, Sectors.vac] using
      ((D.horizontal.2 _ _).mpr hx).tendsto_slope_zero
  have hyLimit :
      Tendsto (fun t : ℝ => t⁻¹ • (S.displacement (t • (Complex.I • f)) S.vac - S.vac))
        (𝓝[≠] 0) (𝓝 (Complex.I • y)) := by
    simpa only [zero_add, zero_smul, S.displacement_zero, Sectors.vac] using
      ((D.vertical.2 _ _).mpr hy).tendsto_slope_zero
  have hOutput : (-1/2 : ℂ) • (Complex.I • x + Complex.I • (Complex.I • y)) = 0 := by
    rw [smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
    calc
      _ = (1/2 : ℂ) • (y - Complex.I • x) := by module
      _ = 0 := by rw [← hRow]; simp [pairAmp]
  have hLimit := (hxLimit.add (hyLimit.const_smul Complex.I)).const_smul (-1/2 : ℂ)
  rw [hOutput] at hLimit
  have hLift := (P.continuous.tendsto (0 : H.E)).comp hLimit
  rw [map_zero] at hLift
  refine hLift.congr fun t => ?_
  simp only [Function.comp_apply, P.map_smul_of_tower (t⁻¹ : ℝ), map_smul, map_add, ← hDiff]
  rw [smul_comm (t⁻¹ : ℝ) (-1/2 : ℂ), smul_add (t⁻¹ : ℝ),
    smul_comm (t⁻¹ : ℝ) Complex.I]

end QG.Scalar.Measurements.Stations
