import QG.Scalar.Measurements.Stations.QuantumFields.StationWickPrecut
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickRestricted
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickHighCut
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickTranslated
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickParts
import QG.Scalar.Measurements.Stations.QuantumFields.StationWickScale
import QG.Scalar.Measurements.Stations.Writing.StationNuclearProbe

/-! Uniform comparison on the two physical energy cuts for the entire incident real plane. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option synthInstance.maxSize 1024

attribute [local instance] InnerProductSpace.complexToReal faceOneBodyRealNormed
  faceOneBodySubmoduleInner faceOneBodySubmoduleNormed faceOneBodyOpNorm

variable {c : Constants} {H : Hilbert}

/-- On each projected input the difference generator is a degree-three
column in the weighted low label. The column precedes the incident list. -/
theorem stationWriterPrecut_column (F : Fock H c.hbar) (A : Shear c)
    (b : WhiteBasis) {d R : ℝ} (hd : 0 ≤ d) (hR : 1 ≤ R) :
    ∃ M > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L),
      let T := M * (1 + Real.log (2 + 2*L))^2
      let U := stationWickPull_uncut A (zero_lt_one.trans_le hL)
      let V := stationWickPull_high A (zero_lt_one.trans_le hL) R
      let D := C * Real.sqrt ((1+Real.log L)^7) / L * (1+T/c.hbar)^3 * (1+T)^3
      let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
      1 ≤ T → ∀ v : H.E, ∃ Y : StationWickColumn FaceOneBody H.E, Y.Bound (D * ‖v‖) ∧
        ∀ (f : Amp), Amplitude f → ∀ z : FaceOneBody,
          frameRep z =ᵐ[volume] {k : Space3 | c.hbar * ‖k‖ ≤ T}.indicator (weightAmp W f) →
          Graph (((U.form (shift f)).sub (V.form (shift f))).stoneSpectrum
            (faceFockSectors F) b).operator (F.energy.P (Iic d) v) (Y.eval z) := by
  obtain ⟨M,hM,hPoly⟩ := stationWickRestricted_poly c hR
  obtain ⟨C,hC,hTranslate⟩ := stationWickTranslated F A b hd
  refine ⟨M,hM,4*C,by positivity,?_⟩
  intro L hL T U V D W hT v
  let S := faceFockSectors F
  let P := F.energy.P (Iic d)
  let K := C * Real.sqrt ((1+Real.log L)^7) / L * (1+T/c.hbar)^3 * (1+T)^3
  have hK : 0 ≤ K := by dsimp only [K]; positivity [c.quantum, zero_le_one.trans hL, zero_le_one.trans hT]
  obtain ⟨Y,hY,hy⟩ := stationWickParts S b U V (stationWickLow c T) (P v)
    (mul_nonneg hK (norm_nonneg v)) (hTranslate R hR hL T hT v)
  have hCost : D * ‖v‖ = 4 * (K * ‖v‖) := by dsimp only [D,K]; ring
  refine ⟨Y,hCost.symm ▸ hY,?_⟩
  intro f hf z hz
  let G := fun t => (U.form t).sub (V.form t)
  let y := stationWickSupport_low c T (shift f)
  have hOrd : Graph ((G y).stoneSpectrum S b).operator (P v) (Y.eval z) := by
    rw [show y = stationWickLow c T z from (stationWickLow_eq_low c T hf z hz).symm]
    exact hy z
  have hDiff (n : ℕ) (x : Fin n → ℝ) :
      (G (shift f)).poly b n x = 1 * (G y).poly b n x + 0 * (G y).poly b n x := by
    rw [one_mul, zero_mul, add_zero]
    exact hPoly A hL (shift f) b n x
  simpa only [one_smul, zero_smul, add_zero] using
    stationWickStone_pair S b (G y) (G y) (G (shift f)) 1 0 hDiff hOrd hOrd

/-- The scale threshold is uniform over all finite rectangular polynomials,
including their idle coordinates, labels in the real nuclear space, and
complex coefficients. The norm on the right is the physical writer norm. -/
theorem stationWriterPrecut (F : Fock H c.hbar) (A : Shear c) (b : WhiteBasis)
    {N : Submodule ℝ FaceOneBody} {K : ℝ} {m : ℕ}
    (hK : 0 ≤ K) (hTrace : StationRealNuclear c N K m) {R d δ : ℝ}
    (hR : 1 ≤ R) (hd : 0 ≤ d) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ (ι : Type) [Fintype ι]
      (r : ι → ℕ) (f : ι → Amp) (a : ι → ℂ) (hf : ∀ i, Amplitude (f i)),
      (∀ i, faceOneBodyOfAmp (f i) (hf i) ∈ N) →
      let X := fun U => stationWickPolynomial U c.hbar (faceFockSectors F) b r f a
      let P := F.energy.P (Iic d)
      FaceWriterPrecut (H := H) (K := joint H ℕ) P (amplify ℕ P)
        (X (stationWickPull_uncut A hL)) (X (stationWickPull_high A hL R)) δ := by
  obtain ⟨M,hM,C,hC,hCol⟩ := stationWriterPrecut_column F A b hd hR
  obtain ⟨J,hJ,hHigh⟩ := stationWickPull_high_weyl_cut_bound F A b hd
  let S := faceFockSectors F
  let P := F.energy.P (Iic d)
  have hP : IsStarProjection P := by
    refine ⟨?_,F.energy.symm _ measurableSet_Iic⟩
    change P * P = P
    simpa only [Set.inter_self] using
      (F.energy.inter (Iic d) (Iic d) measurableSet_Iic measurableSet_Iic).symm
  let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
  have hJ' : 0 < J + 3 := by positivity
  filter_upwards [stationWickScale c.hbar M C (J+3) K m δ c.quantum hM hC hJ' hK hδ,
    eventually_ge_atTop 1] with L hScale hL
  intro hL'
  let T := M * (1 + Real.log (2 + 2*L))^2
  let U := stationWickPull_uncut A hL'
  let V := stationWickPull_high A hL' R
  let D := C * Real.sqrt ((1+Real.log L)^7) / L * (1+T/c.hbar)^3 * (1+T)^3
  let B := K * (1+T)^m + 1
  obtain ⟨hT,hSmall,t,ht,hBudget⟩ := hScale
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hD : 0 ≤ D := by dsimp only [D]; positivity [c.quantum]
  have hLabels : StationWickIncrement U c.hbar S b P W (J + 3) ∧
      StationWickIncrement V c.hbar S b P W (J + 3) := by
    apply stationWickIncrement_of_column (E := FaceOneBody) U V c.quantum S b P hP W hJ.le hD
      hSmall (hHigh R hR L hL)
    intro f hf hw v
    obtain ⟨z,hz,hRep⟩ := stationWickRestricted_input c T hw
    obtain ⟨Y,hY,hEq⟩ := hCol hL hT v
    exact ⟨z,Y,hz,hY,hEq f hf z hRep⟩
  intro ι _ r f a hf hN
  obtain ⟨n,g,u,hg,hw,hIn,hOut,hReconstruct⟩ := stationNuclearProbe_exists hTrace hK hT' ht f hf hN
  refine stationWickPrecut U V c.quantum S b P hP W hJ'.le hD hδ.le hLabels.1 hLabels.2
    r f a hf g hg hw u ?_ ?_
  · intro v
    obtain ⟨Y,hY,hEq⟩ := hCol hL hT v
    exact ⟨Y,hY,fun i => hEq (f i) (hf i) _ (hReconstruct i)⟩
  · intro Z
    have hZ : 0 ≤ Z := Real.sqrt_nonneg _
    have hZ' : Z ≤ t⁻¹ * Real.sqrt B := hOut
    refine le_trans ?_ hBudget
    exact add_le_add (mul_le_mul_of_nonneg_left hIn (by positivity))
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hZ' (pow_le_pow_left₀ hZ hZ' 2)) (pow_le_pow_left₀ hZ hZ' 3))
        (mul_nonneg (inv_nonneg.mpr c.quantum.le) hD))

end QG.Scalar.Measurements.Stations
