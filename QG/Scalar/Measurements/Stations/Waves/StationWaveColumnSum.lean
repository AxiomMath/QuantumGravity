import QG.Scalar.Measurements.Stations.Waves.StationWaveMarchColumn

/-! The polarized reading is the sum of its Cartesian columns. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology Fields.frameTangentTopology

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveColumnSum {c : Constants} {N : ℕ} (F : EinsteinFlow c) (χ : Test)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (p : Time → Function3) (t : Time) (l : ℝ) (Z : amplitudeSpace →L[ℝ] Radial)
    (u : Slots) :
    let v := pilotGrazingMarchState F χ a V G p t l
    let read := fun y => Z (v y).1 + Complex.I • Z (v (Complex.I • y)).1
    read u = ∑ i : Component, read (Pi.single i (u i)) := by
  intro v read
  have hFold (q : List Factor) (x y : amplitudeSpace) :
      q.foldl (fun z d => NormedSpace.exp (-flightFramePart d) z) (x + y) =
        q.foldl (fun z d => NormedSpace.exp (-flightFramePart d) z) x +
        q.foldl (fun z d => NormedSpace.exp (-flightFramePart d) z) y := by
    induction q generalizing x y with
    | nil => rfl
    | cons d q ih =>
      simp only [List.foldl_cons, map_add, ih]
  have hProject (x y : Slots) : (v (x + y)).1 = (v x).1 + (v y).1 := by
    simp only [v, stationWaveMarchColumn, stationWaveUndo, hFold, map_add]
  have hReadAdd (x y : Slots) : read (x + y) = read x + read y := by
    simp only [read, smul_add, hProject, map_add]
    abel
  have hReadZero : read 0 = 0 := by
    apply add_left_cancel (a := read 0)
    simpa only [add_zero] using (hReadAdd 0 0).symm
  let readHom : Slots →+ Radial :=
    { toFun := read
      map_zero' := hReadZero
      map_add' := hReadAdd }
  calc
    read u = readHom (∑ i : Component, Pi.single i (u i)) := by
      exact congrArg read (LinearMap.sum_single_apply (fun _ : Component => FourierLp) u).symm
    _ = ∑ i : Component, read (Pi.single i (u i)) :=
      map_sum readHom (fun i => Pi.single i (u i)) Finset.univ

end QG.Scalar.Measurements.Stations
