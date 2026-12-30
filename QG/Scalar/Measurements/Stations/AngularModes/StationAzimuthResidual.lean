import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthMass
import QG.Scalar.Measurements.Stations.AngularModes.StationOddCoefficients

/-! Coordinates of the exact profile difference, before applying the inverse. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.StationPlacement QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 650000

theorem stationAzimuth_residual {N : ℕ} {k : Scale N} {O : Fin 5 → Disk}
    (M : StationOddMenu k O) (A : Layout k) (a : A.Ports → Bool → ℝ)
    (v : Fin k.cols × Fin k.s × Fin 5 → ModeIndex → ℝ) {ρ : Type} {n : ℕ}
    {W : StationCellPoint → Matrix ρ (Fin n × Bool) ℝ} {U : Set StationCellPoint}
    {G b y r : ℝ} {u : Param} (T : StationCellChoice W U G b u y r)
    (F : StationCellBasis n) (θ : Param) (cell : Fin A.rows → Cell) :
    let f := fun i s => T.placed F s (stationCellCoord b θ (cell i))
    let Y := ∑ j, ∑ s, a j s • M.row (A := A) f j s
    let Z := fun m => T.radial F θ cell (stationAzimuthCoeff A a (fun j => M.column j - v j) m)
    Y - Z = ∑ j, ∑ s, a j s • stationColumnProfile (v (j.1.2,j.2)) (f j.1.1 s) := by
  intro f Y Z
  rw [sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
  let d := fun j => M.column j - v j
  have h : Y - (∑ j, ∑ s, a j s • stationColumnProfile (v (j.1.2,j.2)) (f j.1.1 s)) =
      ∑ j, ∑ s, a j s • stationColumnProfile (d (j.1.2,j.2)) (f j.1.1 s) := by
    simp only [Y,← Finset.sum_sub_distrib,← smul_sub]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    funext m x
    simp only [StationOddMenu.row,stationColumnProfile,d,Pi.sub_apply,sub_mul]
  rw [h]
  have hBool (g : Bool → ℝ) : (∑ s, g s) = g false + g true :=
    (Fintype.sum_bool g).trans (add_comm _ _)
  funext m x
  simp only [stationColumnProfile,Z,StationCellChoice.radial,StationCellChoice.row,
    stationAzimuthCoeff,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_prod_type,
    hBool,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc,f,d]

end QG.Scalar.Measurements.Stations
