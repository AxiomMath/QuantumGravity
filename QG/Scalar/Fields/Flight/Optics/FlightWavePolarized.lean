import QG.Scalar.Fields.Flight.Optics.FlightWavePolar
import QG.Scalar.Fields.Flight.Optics.FlightWaveOffTime

/-! Exact two-reading form of the off-time inequalities on smooth annular
odd sources. It keeps the original incident tests at both signs, the
physical shell and the same real symplectic transformation. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_wave_polarized {I : Band} {a b l t M δ : ℝ} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (P : StationWaveProbes I X b t a l u v g) (c : Constants) (T : Tangent)
    (ha : a < l) (K : StationWaveColumns) (hM : 0 ≤ M)
    (h : ∀ i (y : flightRadialCore), ∃ U Z,
      FlightWavePair c T (fun w => ⟪stationWaveCoeff ha (P.path w) i,y.val⟫_ℂ) U Z ∧
      K i y.val = U + Complex.I • Z) :
    StationWaveOffTime b (l-a) M δ K ↔
      ∀ i : ModeIndex × ℤ, i.1.type = .odd → ∀ y : flightRadialCore,
        let r := fun w => ⟪stationWaveCoeff ha (P.path w) i,y.val⟫_ℂ
        (0 ≤ i.2 → ∀ p, |flightWaveProbe c T r p| ≤
          2 * (M * ‖y‖ / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 * ‖p‖)) ∧
        ∀ H : ℝ, 1 ≤ H → |Records.dialCenteredFreq (l-a) i.2| < δ*H →
          ∀ p : QG.Scalar.Laboratory.FaceOneBody, stationWaveProjection b H p.val = p.val →
            |flightWaveProbe c T r p| ≤
              2 * (M * ‖y‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 * ‖p‖) := by
  have hPos (i : ModeIndex × ℤ) (y : flightRadialCore) (H : ℝ) (hH : 1 ≤ H) :
      0 ≤ M * ‖y‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 := by
    have hH₀ := zero_le_one.trans hH
    positivity
  constructor
  · intro hK i _ y r
    obtain ⟨U,Z,hPair,hEq⟩ := h i y
    constructor
    · intro hi
      apply (hPair.bound (hPos i y 1 le_rfl)).mp
      rw [← hEq]
      exact hK.sign i hi y.val
    · intro H hH hi
      apply (hPair.shell (hPos i y H hH) b H).mp
      rw [← hEq]
      exact hK.shell H hH i hi y.val
  intro hOdd
  apply flight_wave_offtime K
  intro i y
  obtain ⟨U,Z,hPair,hEq⟩ := h i y
  rw [hEq]
  by_cases hi : i.1.type = .odd
  · exact ⟨fun hn => (hPair.bound (hPos i y 1 le_rfl)).mpr ((hOdd i hi y).1 hn),
      fun H hH hFreq => (hPair.shell (hPos i y H hH) b H).mpr
        ((hOdd i hi y).2 H hH hFreq)⟩
  have hZero (w : Label) : stationWaveCoeff ha (P.path w) i = 0 := by
    simp [stationWaveCoeff,P.odd w i.1 hi,Function.comp_def,Records.clockColumnCoeffOn,
      fourierCoeffOn_eq_integral]
  have hU : U = 0 := by
    apply flight_wave_unique c T
    intro w
    rw [(hPair w).1]
    simp [hZero]
  have hZ : Z = 0 := by
    apply flight_wave_unique c T
    intro w
    rw [(hPair w).2]
    simp [hZero]
  simp only [hU,hZ,smul_zero,zero_add,norm_zero,Submodule.coe_zero,map_zero]
  exact ⟨fun _ => hPos i y 1 le_rfl,fun H hH _ => hPos i y H hH⟩

end QG.Scalar.Fields
