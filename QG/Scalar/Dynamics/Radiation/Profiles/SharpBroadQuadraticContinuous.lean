import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumSource
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPrice

/-! Continuity of the fixed-shell quadratic in the unweighted centre norm. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {N : ℕ} {c : Constants}

/-- Restricting the dilated centre to the shell does not increase its norm. -/
theorem broad_shell_cost (w : SplittingWindows N c) (i : ℕ) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) :
    pulseShellCost w i (dilate L (L • f)) ≤
      (wickVertexDyadicStageLength (w.J i)^122 * (idealColourCutRadius w i)⁻¹ * L) * normAmp f := by
  let A := wickVertexDyadicStageLength (w.J i)^122 * (idealColourCutRadius w i)⁻¹
  have hA : 0 ≤ A := by dsimp only [A]; positivity [idealColourCut_radius_one w i]
  change A * normAmp (idealColourLocalCenter w i (dilate L (L • f))) ≤ (A*L)*normAmp f
  calc
    _ ≤ A * normAmp (dilate L (L • f)) :=
      mul_le_mul_of_nonneg_left (pulseLocal_norm w i (dilate_valid hL (line_valid hf L))) hA
    _ = _ := by
      rw [normAmp_dilate hL, normAmp_smul_real hf hL.le]
      exact (mul_assoc A L (normAmp f)).symm

/-- At a fixed shell, dilation and the translated quadratic preserve
continuity in the ordinary amplitude norm on each free-energy core vector. -/
theorem broad_quadratic_continuous (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {I : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ s, Amplitude (f s))
    (hs : ∀ s ∈ I, Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f s))))
    (hc : ContinuousOn (fun s => ampLp (f s)) I)
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy) :
    ContinuousOn (fun s => (completedSectors.scaling L).symm
      (newtonCubicQuadratic C w i hL (hf s) (newtonCubicScaled c hL v))) I := by
  let S := completedSectors
  let U := S.scaling L
  let x := newtonCubicScaled c hL v
  let X (s : ℝ) := dilate L (L • f s)
  let q (s : ℝ) := newtonCubicQuadratic C w i hL (hf s) x
  let A := wickVertexDyadicStageLength (w.J i)^122 * (idealColourCutRadius w i)⁻¹ * L
  let r := idealColourCutRadius w i
  let W := pulseShellWidth w
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 0 ≤ A := by dsimp only [A]; positivity [idealColourCut_radius_one w i]
  have hr := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hW := zero_le_one.trans (pulseShellWidth_one w)
  have hX (s : ℝ) : Amplitude (X s) := dilate_valid hL₀ (line_valid (hf s) L)
  obtain ⟨K₀,hK₀,hBands⟩ := newton_cubic_bands C w
  obtain ⟨hGraph, _, hSymbol, hBand⟩ := hBands i
  have hBase : Graph ((S.fock c.hbar).energy.power 1) v.val
      (movingCorePower (S.fock c.hbar).energy 1 v) := by
    simpa only [Nat.cast_one] using movingCorePower_graph (S.fock c.hbar).energy 1 v
  obtain ⟨z,hz,_⟩ := sharpReturn_scaling_power c S hL₀ (zero_le_one : (0:ℝ) ≤ 1) hBase
  have hz₁ : Graph ((S.fock (1*c.hbar)).energy.power 1) x.val z := by
    rw [one_mul]
    exact hz
  let K := 3*K₀*(W+r)*‖z‖*A
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hDist (s : ℝ) (hsi : s ∈ I) (t : ℝ) (hti : t ∈ I) :
      dist (U.symm (q s)) (U.symm (q t)) ≤ K * dist (ampLp (f s)) (ampLp (f t)) := by
    let Y := X s - (1:ℝ) • X t
    have hY : Amplitude Y := by simpa only [Y, one_smul] using amplitude_sub (hX s) (hX t)
    have hYW : Amplitude (weightAmp (softConcentrationWeight c 255) Y) := by
      simpa only [Y, one_smul, weightAmp_sub] using amplitude_sub (hs s hsi) (hs t hti)
    have hYEq : Y = dilate L (L • (f s-f t)) := by
      simp only [Y, X, one_smul, smul_sub]
      funext k a
      simp only [dilate, Pi.sub_apply, mul_sub]
    let T := newtonCubicShell C w i
    let P := idealColourQuadratic S c T hY hYW
    have hDiff : P x = q s - q t := calc
      _ = idealColourQuadratic S c T (hX s) (hs s hsi) x -
          (1:ℝ) • idealColourQuadratic S c T (hX t) (hs t hti) x :=
        idealColourQuadratic_centre_sub_smul S c T hGraph hSymbol 1
          (hX s) (hs s hsi) (hX t) (hs t hti) hY hYW x
      _ = _ := by
        dsimp only [q]
        rw [one_smul, newton_cubic_quadratic_eq C w i hL (hf s) (hs s hsi),
          newton_cubic_quadratic_eq C w i hL (hf t) (hs t hti)]
    have hFirst : ‖P x‖ ≤ 3*(K₀*pulseShellCost w i Y*(W+r))*‖z‖ := by
      simpa only [div_one] using (hBand hY hYW).first (L := 1) zero_lt_one x hz₁
    have hCost : pulseShellCost w i Y ≤ A * normAmp (f s - f t) := by
      rw [hYEq]
      exact broad_shell_cost w i hL₀ (amplitude_sub (hf s) (hf t))
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm, ← hDiff, dist_eq_norm,
      ← ampLp_sub (hf s) (hf t), ampLp_norm (amplitude_sub (hf s) (hf t))]
    calc
      _ ≤ 3*(K₀*pulseShellCost w i Y*(W+r))*‖z‖ := hFirst
      _ = (3*K₀*(W+r)*‖z‖)*pulseShellCost w i Y := by ring
      _ ≤ (3*K₀*(W+r)*‖z‖)*(A*normAmp (f s-f t)) :=
        mul_le_mul_of_nonneg_left hCost (by positivity)
      _ = _ := by dsimp only [K]; ring
  apply Metric.continuousOn_iff.mpr
  intro t ht ε hε
  have hK₁ : 0 < K+1 := by positivity
  obtain ⟨δ,hδ,hClose⟩ := Metric.continuousOn_iff.mp hc t ht (ε/(K+1)) (div_pos hε hK₁)
  refine ⟨δ,hδ,?_⟩
  intro s hsi hst
  have hSmall := hClose s hsi hst
  apply (hDist s hsi t ht).trans_lt
  calc
    K * dist (ampLp (f s)) (ampLp (f t)) ≤ (K+1)*dist (ampLp (f s)) (ampLp (f t)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (K+1)*(ε/(K+1)) := mul_lt_mul_of_pos_left hSmall hK₁
    _ = ε := by field_simp

end QG.Scalar.Dynamics.Radiation
