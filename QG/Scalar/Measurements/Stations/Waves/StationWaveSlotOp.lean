import QG.Scalar.Measurements.Stations.Waves.StationWaveMarchColumn

/-! A single real-linear Cartesian reading represents every scale. -/

noncomputable section

open MeasureTheory
open scoped Classical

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

theorem stationWaveSlotOp {c : Constants} {N : ℕ} (F : EinsteinFlow c) (χ : Test)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (p : Time → Function3) (t : Time) (Z : amplitudeSpace →L[ℝ] Radial)
    (i : Component) :
    ∃ T : FourierLp →L[ℝ] Radial, ∀ l : ℝ, ∀ f : FourierLp,
      let v := pilotGrazingMarchState F χ a V G p t l
      let x : Slots := Pi.single i f
      T f = Z (v x).1 + Complex.I • Z (v (Complex.I • x)).1 := by
  let E (d : Factor) : FrameOp := NormedSpace.exp (-flightFramePart d)
  let q := (a t.1).map (fun f => f t.2)
  let A := pilotGrazingLogOp (p t)
  have hFold (ds : List Factor) (B : FrameOp) (z : amplitudeSpace) :
      (ds.foldl (fun C d => (E d).comp C) B) z =
        ds.foldl (fun w d => E d w) (B z) := by
    induction ds generalizing B with
    | nil => rfl
    | cons d ds ih =>
      simpa only [List.foldl_cons, ContinuousLinearMap.comp_apply] using ih ((E d).comp B)
  let U : FrameOp := (NormedSpace.exp (-A)).comp
    (q.foldl (fun C d => (E d).comp C) (ContinuousLinearMap.id ℝ amplitudeSpace))
  have hU (z : amplitudeSpace) : U z = stationWaveUndo A q z := by
    simp only [U, ContinuousLinearMap.comp_apply, hFold, ContinuousLinearMap.id_apply]
    rfl
  let slot : FourierLp →L[ℂ] Slots := ContinuousLinearMap.single ℂ (fun _ : Component => FourierLp) i
  let M : FourierLp →L[ℝ] Radial := Z.comp (U.comp ((V.comp slot).restrictScalars ℝ))
  let Jin : FourierLp →L[ℝ] FourierLp := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let Jout : Radial →L[ℝ] Radial := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  refine ⟨M + Jout.comp (M.comp Jin), ?_⟩
  intro l f v x
  have hx : slot f = x := rfl
  have hix : slot (Complex.I • f) = Complex.I • x := by rw [map_smul, hx]
  change Z (U (V (slot f))) + Complex.I • Z (U (V (slot (Complex.I • f)))) =
    Z (v x).1 + Complex.I • Z (v (Complex.I • x)).1
  simp only [hU, hx, hix, v, stationWaveMarchColumn, A, q]

end QG.Scalar.Measurements.Stations
