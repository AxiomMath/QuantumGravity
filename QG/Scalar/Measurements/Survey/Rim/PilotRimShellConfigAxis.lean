import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumUniform
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellScale

/-! Normalization of the exact configuration slot and assembly of its weak correction. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The square of the installed axis scale leaves exactly the inverse
carrier squared in the normalized position Hessian. -/
theorem pilotRimShell_configurationAxis_scale {c : Constants} (E : StationaryEnergy c)
    (f : TT) (y : Amp) {K : ℝ} (hK : 0 < K) :
    let y₀ := coordinates 2 y
    let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c 0 K f))
    let v := coordinates 2 (energyData c ((f,0),(0,0)))
    fderiv ℝ (fderiv ℝ E.e) y₀ q q / (c.hbar*K) =
      fderiv ℝ (fderiv ℝ E.e) y₀ v v / K^2 := by
  intro y₀ q v
  let s := Real.sqrt (c.hbar/K)
  have hw : toEnergy c (pilotChosenRimAxis c 0 K f) = s • energyData c ((f,0),(0,0)) := by
    rw [pilotChosenRimAxis, ite_eq_left (show (0 : Fin 6) = 0 from rfl)]
    funext k
    simp only [toEnergy,energyData,weightedAmp,Pi.smul_apply,s,
      smul_comm (Real.sqrt (c.hbar * ‖k‖))]
    rfl
  have hq : q = s • v := by
    change coordinates 2 (toEnergy c (pilotChosenRimAxis c 0 K f)) = _
    rw [hw,coordinates_smul s (CarrierLabels.smoothLabels c _ 2)]
  have hs : s*s = c.hbar/K := by
    rw [← pow_two, Real.sq_sqrt (div_nonneg c.quantum.le hK.le)]
  rw [hq]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul]
  rw [← mul_assoc,hs]
  field_simp [hK.ne', c.quantum.ne']

/-- A bound on the diagonal and the compact mixed tests yields the
normalized configuration bound for the reduced energy. -/
theorem pilotRimShell_configurationAxis_of_action {c : Constants} (E : StationaryEnergy c)
    {y : Amp} (hy : inBall E.radius y) (hs : SmoothEnergy y)
    (f : TT) {K L D main : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (hDiag : let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((f,0),(0,0)))
      |fderiv ℝ (fderiv ℝ E.A) (p,E.w p) (v,0) (v,0) - main| ≤ D)
    (hMix : ∀ a : TestAux, compactAux a →
      let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((f,0),(0,0)))
      |fderiv ℝ (fderiv ℝ E.A) (p,E.w p) (v,0) (0,includeAux 2 a)| ≤
        L * dirichlet (testAux a)) :
    let p := coordinates 2 y
    let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c 0 K f))
    |fderiv ℝ (fderiv ℝ E.e) p q q / (c.hbar*K) - main/K^2| ≤
      (D + E.bound * L^2)/K^2 := by
  intro p q
  let w := energyData c ((f,0),(0,0))
  let v := coordinates 2 w
  have hw : SmoothEnergy w := CarrierLabels.smoothLabels c _
  have hCorrection := E.rimShell_auxiliaryCorrection hy hs hw hL hMix
  let H := fderiv ℝ (fderiv ℝ E.A) (p,E.w p) (v,0) (v,0)
  let R := fderiv ℝ (fderiv ℝ E.e) p v v
  change |R-H| ≤ E.bound * L^2 at hCorrection
  change |H-main| ≤ D at hDiag
  have hErr : |R-main| ≤ D + E.bound * L^2 := by
    have h := (abs_add_le (R-H) (H-main)).trans (add_le_add hCorrection hDiag)
    rwa [show R-H+(H-main) = R-main by ring,add_comm (E.bound * L^2)] at h
  rw [pilotRimShell_configurationAxis_scale E f y hK, ← sub_div, abs_div,
    abs_of_nonneg (sq_nonneg K)]
  exact div_le_div_of_nonneg_right hErr (sq_nonneg K)

end QG.Scalar.Measurements.Stations
