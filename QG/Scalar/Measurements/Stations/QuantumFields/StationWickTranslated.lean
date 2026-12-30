import QG.Scalar.Measurements.Stations.QuantumFields.StationWickLow
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickQuadratic
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickMove
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickStone
import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! Translated Wick quadratic graph estimates on the original Fock energy cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

private theorem stationWickTranslated_energy_event {H : Hilbert} {h : ℝ}
    (F : Fock H h) {B : Set ℝ} (hB : MeasurableSet B) :
    ((faceFockSectors F).fock h).energy.P B = F.energy.P B := by
  let S := faceFockSectors F
  let G := S.fock h
  refine ContinuousLinearMap.ext fun v => S.ext fun n => ?_
  have hPull := G.particles (Prod.fst ⁻¹' B) (measurable_fst hB) n v
  have hOriginal := F.particles (Prod.fst ⁻¹' B) (measurable_fst hB) n v
  rw [← G.totalEnergy B hB] at hPull
  rw [← F.totalEnergy B hB] at hOriginal
  filter_upwards [hPull, hOriginal] with k h₁ h₂
  exact h₁.trans h₂.symm

private theorem stationWickTranslated_projected_energy {H : Hilbert} {h : ℝ}
    (F : Fock H h) (hh : 0 < h) {d : ℝ} (hd : 0 ≤ d) (v : H.E) :
    ∃ u, Graph (((faceFockSectors F).fock h).energy.power 1) (F.energy.P (Iic d) v) u ∧
      ‖u‖ ≤ (1 + d) * ‖v‖ := by
  let S := faceFockSectors F
  let E := (S.fock h).energy
  have he : E.P (Iic d) = F.energy.P (Iic d) :=
    stationWickTranslated_energy_event F measurableSet_Iic
  obtain ⟨u, hu, hNorm⟩ := newton_projected_power (S.energyScale hh).nonnegative
    (show (0 : ℝ) ≤ 1 from zero_le_one) hd v
  change Graph (E.power 1) (E.P (Iic d) v) u at hu
  rw [he] at hu
  exact ⟨u, hu, by simpa only [Real.rpow_one] using hNorm⟩

/-- Translating the low-band uncut-minus-high quadratic preserves its Stone
graph on the original Fock energy cut, with a uniform bound in the incident
label and the normalized translation. -/
theorem stationWickTranslated {H : Hilbert} {c : Constants}
    (F : Fock H c.hbar) (A : Shear c) (b : WhiteBasis) {d : ℝ} (hd : 0 ≤ d) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, 1 ≤ R → ∀ {L : ℝ} (hL : 1 ≤ L), ∀ T : ℝ, 1 ≤ T →
      let U := stationWickPull_uncut A (zero_lt_one.trans_le hL)
      let V := stationWickPull_high A (zero_lt_one.trans_le hL) R
      let D := C * Real.sqrt ((1+Real.log L)^7) / L * (1+T/c.hbar)^3 * (1+T)^3
      let s := stationWickLow c T
      ∀ (v : H.E) (z w : FaceOneBody), ‖w‖ ≤ 1 →
        ∃ y, Graph ((((U.form (s z)).sub (V.form (s z))).quadraticPart.translated
          (s w)).stoneSpectrum (faceFockSectors F) b).operator (F.energy.P (Iic d) v) y ∧
          ‖y‖ ≤ D * ‖v‖ * ‖z‖ := by
  let S := faceFockSectors F
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨M, hM, hMove⟩ := stationWickMove_low_graph_bound S c.quantum
  obtain ⟨K, hK, hQuad⟩ := stationWick_quadratic_graphControl A S b
  obtain ⟨W, hW, hWeight⟩ := stationWickLow_weight c
  refine ⟨K 0 * W * M * (1+d), by positivity [hK 0], ?_⟩
  intro R hR L hL T hT U V D s v z w hw
  let P := ((U.form (s z)).sub (V.form (s z))).quadraticPart
  let v₀ := F.energy.P (Iic d) v
  obtain ⟨u, hu, hNormU⟩ := stationWickTranslated_projected_energy F c.quantum hd v
  obtain ⟨g, hg, hNormG, hSupport, hShift⟩ := stationWickLow_exists_amp c T w
  obtain ⟨u', hu', hNormU'⟩ := hMove T hT g hg (hNormG.trans hw) hSupport v₀ u hu
  have hInput : S.displacement g v₀ = graphInverse E 1 u' :=
    (graphInverse_iff hE 1 _ _).mp (by simpa only [Nat.cast_one] using hu')
  obtain ⟨J, _, _, hJ, _, _, hGraph, _, _⟩ := hQuad R hR hL (s z)
    (fun m => (hWeight T hT z m).1) 0
  have hGraph' : Graph (P.stoneSpectrum S b).operator (S.displacement g v₀) (J u') :=
    hInput.symm ▸ hGraph u'
  have hTranslated := stationWickStone_translate S b P hg hGraph'
  have hShift' : shift g = s w := hShift
  rw [hShift'] at hTranslated
  refine ⟨(S.displacement g).symm (J u'), hTranslated, ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  let Q := K 0 * Real.sqrt ((1+Real.log L)^7) / L
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity [hK 0]
  have hN : ‖J‖ ≤ Q * (W * (1+T/c.hbar)^3 * ‖z‖) := by
    change ‖J‖ ≤ Q * normAmp (weightAmp (stationWickWeight 3) (frameRep (s z))) at hJ
    exact hJ.trans (mul_le_mul_of_nonneg_left (hWeight T hT z 3).2 hQ)
  have hN' : ‖u'‖ ≤ M * (1+T)^3 * ((1+d)*‖v‖) :=
    hNormU'.trans (mul_le_mul_of_nonneg_left hNormU (by positivity [zero_le_one.trans hT]))
  calc
    ‖J u'‖ ≤ ‖J‖ * ‖u'‖ := J.le_opNorm u'
    _ ≤ (Q * (W * (1+T/c.hbar)^3 * ‖z‖)) * (M * (1+T)^3 * ((1+d)*‖v‖)) :=
      mul_le_mul hN hN' (norm_nonneg _) (by positivity [c.quantum, zero_le_one.trans hT])
    _ = _ := by dsimp only [D, Q]; ring

end QG.Scalar.Measurements.Stations
