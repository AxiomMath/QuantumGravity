import QG.Scalar.Measurements.Stations.Waves.StationWaveDifference

/-! A pointwise current bound for two solutions with different potentials. -/

noncomputable section

open QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private stationWaveResidual_sub from QG.Scalar.Measurements.Stations.Waves.StationWaveDifference

set_option autoImplicit false

theorem stationVary_point {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > (0:ℝ), ∀ {R δ : ℝ} {u v U V : ℝ × ℝ → ℝ},
    StationWaveControl R 0 B 0 u v → StationWaveControl R 0 B 0 U V →
    ∀ (m : ModeIndex) (Y Z : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
    0 ≤ p.1 → p.1+p.2 ≤ R → 0 < p.2 →
    ContDiffAt ℝ 2 Y p → ContDiffAt ℝ 2 Z p →
    stationWaveResidual (stationWavePotential id u v m) Y p = 0 →
    stationWaveResidual (stationWavePotential id U V m) Z p = 0 →
    |stationWavePotential id u v m p - stationWavePotential id U V m p| ≤
      (1+(m.degree:ℝ))^2 * δ →
    let k := (1+(m.degree:ℝ))^2 * δ^2
    let E := fun q => stationWaveDensity (stationWaveMass id u m) (Y-Z) q +
      k * stationWaveDensity (stationWaveMass id U m) Z q
    let F := fun q => stationWaveFlux (Y-Z) q + k * stationWaveFlux Z q;
    -(C*E p) ≤ angularSliceDeriv E p + radialSliceDeriv F p := by
  obtain ⟨L, hL, hCoeff⟩ := stationWavePotential_bounds hB 0
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  refine ⟨L + 1 + 2 * L^2 + 2 * L, by positivity, ?_⟩
  intro R δ u v U V hControl hCompare m Y Z p ht hR hx hY hZ hYEq hZEq hDifference k E F
  let D : ℝ := 1 + (m.degree : ℝ)
  let W := stationWaveMass id u m
  let M := stationWaveMass id U m
  let P := stationWavePotential id u v m
  let Q := stationWavePotential id U V m
  let X := Y - Z
  let EX := stationWaveDensity W X
  let EZ := stationWaveDensity M Z
  let FX := stationWaveFlux X
  let FZ := stationWaveFlux Z
  have hk : 0 ≤ k := by
    change 0 ≤ D^2 * δ^2
    positivity
  have hAt {a b : ℝ × ℝ → ℝ} (hBox : StationWaveControl R 0 B 0 a b) := by
    obtain ⟨ha, hb⟩ := hBox.regular p ht hR hx.le
    obtain ⟨hxB, hl, hh, hj⟩ := hBox.bounds p ht hR hx.le
    exact hCoeff m id a b p contDiffAt_id ha hb hx hxB hl hh hj
  obtain ⟨hW, _, hWOne, _, hWTime, hWGap, _, _⟩ := hAt hControl
  obtain ⟨hM, _, hMOne, hScale, hMTime, hMGap, _, _⟩ := hAt hCompare
  have hX : ContDiffAt ℝ 2 X p := hY.sub hZ
  have hEnergy (N A : ℝ × ℝ → ℝ) : N p * (A p)^2 ≤ stationWaveDensity N A p := by
    unfold stationWaveDensity
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hGap (N S A : ℝ × ℝ → ℝ) (hOne : 1 ≤ N p) (hNS : |N p - S p| ≤ L) :
      ((N p - S p) * A p)^2 ≤ L^2 * stationWaveDensity N A p := by
    have hValue : (A p)^2 ≤ stationWaveDensity N A p := by
      have hm := mul_le_mul_of_nonneg_right hOne (sq_nonneg (A p))
      exact (by simpa only [one_mul] using hm : (A p)^2 ≤ N p * (A p)^2).trans (hEnergy N A)
    rw [mul_pow]
    exact mul_le_mul (sq_le_sq.mpr (hNS.trans (le_abs_self L))) hValue (sq_nonneg _) (sq_nonneg _)
  have hCross : ((P p - Q p) * Z p)^2 ≤ L * (k * EZ p) := by
    have hSq : (P p - Q p)^2 ≤ (D^2 * δ)^2 :=
      sq_le_sq.mpr (hDifference.trans (le_abs_self _))
    calc
      _ = (P p - Q p)^2 * (Z p)^2 := mul_pow _ _ _
      _ ≤ (D^2 * δ)^2 * (Z p)^2 := mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
      _ = k * (D^2 * (Z p)^2) := by dsimp only [k, D]; ring
      _ ≤ k * ((L * M p) * (Z p)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScale (sq_nonneg _)) hk
      _ = L * (k * (M p * (Z p)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEnergy M Z) hk) hL₀
  have hChange (N S A : ℝ × ℝ → ℝ) :
      stationWaveResidual N A p = stationWaveResidual S A p + (N p - S p) * A p := by
    unfold stationWaveResidual
    ring
  have hResidualX : stationWaveResidual W X p =
      (W p - P p) * X p - (P p - Q p) * Z p := by
    have hSub : stationWaveResidual P X p = stationWaveResidual P Y p - stationWaveResidual P Z p :=
      stationWaveResidual_sub hY hZ
    rw [hChange W P X, hSub, hChange P Q Z, hYEq, hZEq]
    ring
  have hResidualZ : stationWaveResidual M Z p = (M p - Q p) * Z p := by
    rw [hChange M Q Z, hZEq, zero_add]
  have hDivergenceX : -((L+1) * EX p + 2 * (L^2 * EX p) + 2 * (L * (k * EZ p))) ≤
      angularSliceDeriv EX p + radialSliceDeriv FX p := by
    have hBound := stationWaveCurrent_bound hW hX hL₀ (zero_le_one.trans hWOne) hWTime
    have hErr := hGap W P X hWOne hWGap
    have hAbs : |angularSliceDeriv EX p + radialSliceDeriv FX p| ≤
        (L+1) * EX p + 2 * (L^2 * EX p) + 2 * (L * (k * EZ p)) := by
      refine hBound.trans ?_
      rw [hResidualX]
      nlinarith only [hErr, hCross, sq_nonneg ((W p - P p) * X p + (P p - Q p) * Z p)]
    exact (abs_le.mp hAbs).1
  have hDivergenceZ : -((L+1) * EZ p + L^2 * EZ p) ≤
      angularSliceDeriv EZ p + radialSliceDeriv FZ p := by
    have hBound := stationWaveCurrent_bound hM hZ hL₀ (zero_le_one.trans hMOne) hMTime
    rw [hResidualZ] at hBound
    exact (abs_le.mp (hBound.trans (add_le_add le_rfl (hGap M Q Z hMOne hMGap)))).1
  obtain ⟨hEX, hFX, _⟩ := stationWaveCurrent hW hX
  obtain ⟨hEZ, hFZ, _⟩ := stationWaveCurrent hM hZ
  have hDerivE : angularSliceDeriv E p = angularSliceDeriv EX p + k * angularSliceDeriv EZ p :=
    ((seedUpper_sliceU hEX.differentiableAt_one).add
      ((seedUpper_sliceU hEZ.differentiableAt_one).const_mul k)).deriv
  have hDerivF : radialSliceDeriv F p = radialSliceDeriv FX p + k * radialSliceDeriv FZ p :=
    ((seedUpper_sliceR hFX.differentiableAt_one).add
      ((seedUpper_sliceR hFZ.differentiableAt_one).const_mul k)).deriv
  have hEX₀ : 0 ≤ EX p := (mul_nonneg (zero_le_one.trans hWOne) (sq_nonneg _)).trans (hEnergy W X)
  have hEZ₀ : 0 ≤ EZ p := (mul_nonneg (zero_le_one.trans hMOne) (sq_nonneg _)).trans (hEnergy M Z)
  calc
    _ ≤ -((L+1) * EX p + 2 * (L^2 * EX p) + 2 * (L * (k * EZ p))) +
        k * (-((L+1) * EZ p + L^2 * EZ p)) := by
      change -((L + 1 + 2 * L^2 + 2 * L) * (EX p + k * EZ p)) ≤ _
      nlinarith only [mul_nonneg hL₀ hEX₀, mul_nonneg (sq_nonneg L) (mul_nonneg hk hEZ₀)]
    _ ≤ (angularSliceDeriv EX p + radialSliceDeriv FX p) +
        k * (angularSliceDeriv EZ p + radialSliceDeriv FZ p) :=
      add_le_add hDivergenceX (mul_le_mul_of_nonneg_left hDivergenceZ hk)
    _ = _ := by rw [hDerivE, hDerivF]; ring

end QG.Scalar.Measurements.Stations
