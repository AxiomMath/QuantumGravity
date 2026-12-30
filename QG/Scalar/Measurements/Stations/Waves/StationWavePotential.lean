import QG.Scalar.Measurements.Stations.Waves.StationWaveCoefficients
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Uniform pointwise bounds for the physical and regularized wave potentials. -/

noncomputable section

open QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

def stationWavePotential (z : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (m : ModeIndex)
    (p : ℝ × ℝ) : ℝ :=
  angular m * (1 + (z p.2)^2 * u p) / (z p.2)^2 + v p

def stationWaveMass (z : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (m : ModeIndex)
    (p : ℝ × ℝ) : ℝ :=
  1 + angular m * (1 + (z p.2)^2 * u p) / (z p.2)^2

private theorem stationWavePotential_principal (a x b : ℝ) (hx : x ≠ 0) :
    a * (1 + x^2 * b) / x^2 = a / x^2 + a * b := by
  field_simp

/-- The stationary inverse-square term drops out of every positive time jet. -/
theorem stationWavePotential_bounds {B : ℝ} (hB : 1 ≤ B) (d : ℕ) :
    ∃ L ≥ (1:ℝ), ∀ (m : ModeIndex) (z : ℝ → ℝ) (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) z p.2 →
      ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) u p →
      ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) v p →
      0 < z p.2 → z p.2 ≤ B → B⁻¹ ≤ 1 + (z p.2)^2 * u p → 1 + (z p.2)^2 * u p ≤ B →
      (∀ j ≤ d+1, |stationWaveTime u j p| ≤ B ∧ |stationWaveTime v j p| ≤ B) →
      let W := stationWaveMass z u m
      let V := stationWavePotential z u v m
      let D := 1+(m.degree:ℝ)
      ContDiffAt ℝ 1 W p ∧ ContDiffAt ℝ (↑d : WithTop ℕ∞) V p ∧
      1 ≤ W p ∧ D^2 ≤ L * W p ∧ |angularSliceDeriv W p| ≤ L * W p ∧
      |W p - V p| ≤ L ∧ (∀ i, 0 < i → i ≤ d → |stationWaveTime V i p| ≤ L * D^2) ∧
      (B⁻¹ ≤ z p.2 → W p ≤ L * D^2) := by
  obtain ⟨L, hL, hCoeff⟩ := stationWaveCoefficients hB
  refine ⟨L, hL, ?_⟩
  intro m z u v p hz hu hv hx hxB hk hkB hBounds W V D
  have hvValue : |v p| ≤ B := by
    simpa only [stationWaveTime, iteratedDeriv_zero, Prod.eta] using (hBounds 0 (Nat.zero_le _)).2
  obtain ⟨hWone, hScale, hMain, hUpper, hJets⟩ :=
    hCoeff m (z p.2) (1 + (z p.2)^2 * u p) (v p) hx hxB hk hkB hvValue
  have hRadius : ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞) (fun q : ℝ × ℝ => (z q.2)^2) p :=
    (hz.comp p contDiffAt_snd).pow 2
  have hPrincipal : ContDiffAt ℝ (↑(d+1) : WithTop ℕ∞)
      (fun q : ℝ × ℝ => angular m * (1 + (z q.2)^2 * u q) / (z q.2)^2) p :=
    (contDiffAt_const.mul (contDiffAt_const.add (hRadius.mul hu))).div
      hRadius (pow_ne_zero _ hx.ne')
  have hWReg : ContDiffAt ℝ 1 W p :=
    (contDiffAt_const.add hPrincipal).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d))
  have hVReg : ContDiffAt ℝ (↑d : WithTop ℕ∞) V p :=
    (hPrincipal.add hv).of_le (by exact_mod_cast Nat.le_succ d)
  have hWSlice : (fun s : ℝ => W (s,p.2)) =
      fun s => (1 + angular m / (z p.2)^2) + angular m * u (s,p.2) := by
    funext s
    change 1 + angular m * (1 + (z p.2)^2 * u (s,p.2)) / (z p.2)^2 = _
    rw [stationWavePotential_principal _ _ _ hx.ne', add_assoc]
  have hVSlice : (fun s : ℝ => V (s,p.2)) =
      fun s => angular m / (z p.2)^2 + (angular m * u (s,p.2) + v (s,p.2)) := by
    funext s
    change angular m * (1 + (z p.2)^2 * u (s,p.2)) / (z p.2)^2 + v (s,p.2) = _
    rw [stationWavePotential_principal _ _ _ hx.ne', add_assoc]
  have hAngular : angularSliceDeriv W p = angular m * stationWaveTime u 1 p := by
    change deriv (fun s => W (s,p.2)) p.1 = _
    rw [hWSlice, deriv_const_add, deriv_const_mul_field]
    simp only [stationWaveTime, iteratedDeriv_one]
  refine ⟨hWReg, hVReg, hWone, hScale, ?_, hMain, ?_, hUpper⟩
  · rw [hAngular]
    have hFirst := hBounds 1 (Nat.succ_le_succ (Nat.zero_le d))
    exact (hJets _ _ hFirst.1 hFirst.2).1
  · intro i hi hid
    have hOrder : (i : WithTop ℕ∞) ≤ ↑(d+1) := by exact_mod_cast hid.trans (Nat.le_succ d)
    have huSlice : ContDiffAt ℝ i (fun s => u (s,p.2)) p.1 :=
      (hu.of_le hOrder).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    have hvSlice : ContDiffAt ℝ i (fun s => v (s,p.2)) p.1 :=
      (hv.of_le hOrder).comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
    have hTime : stationWaveTime V i p =
        angular m * stationWaveTime u i p + stationWaveTime v i p := by
      change iteratedDeriv i (fun s => V (s,p.2)) p.1 = _
      rw [hVSlice, iteratedDeriv_const_add hi,
        iteratedDeriv_fun_add (contDiffAt_const.mul huSlice) hvSlice, iteratedDeriv_const_mul_field]
      rfl
    rw [hTime]
    have hAt := hBounds i (hid.trans (Nat.le_succ d))
    exact (hJets _ _ hAt.1 hAt.2).2

end QG.Scalar.Measurements.Stations
