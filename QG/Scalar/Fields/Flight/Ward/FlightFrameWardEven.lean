import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOrbit
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardCancel
import QG.Scalar.Measurements.Stations.Ward.StationWardMasterLoad
import QG.Scalar.Measurements.Stations.Ward.StationWardLabel
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf

/-! Positive polar and scalar readings on a single sphere, from the
original metric and scalar and their first derivatives. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Canonical.Null (tangentMix tangentBlock)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Both members of a coupled pair and both low modes use the
same projection formula on the original Green wave. -/
theorem flight_frame_ward_even
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {J R A : Source}
    (hR : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J R true)
    (hA : Green c (P.realize hχ hz).g (P.realize hχ hz).field (P.realize hχ hz).slab J A false)
    (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex)
    (hj : j.type ≠ .odd) (L : SeedMasterLowChart P)
    {p : QuotientPoint} (hp : p ∈ L.positive) :
    V.wave true H j p = flightFrameWardEven P hχ hz H j (A-R) p := by
  obtain ⟨hShape,hMomentum⟩ := flight_frame_ward_orbit P hχ hz hR hA V H j (L.patch hχ hz hp)
  rw [seedMasterBondiWave_move]
  simp only [seedMasterBondiWave,hj,ite_false]
  exact flight_frame_ward_cancel P hχ hz H j (A-R) L hp _ _ hShape hMomentum

open QG.Boson
open Barriers (modes)

variable {hχ : Completion χ} {a : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B} {u v : QuotientPoint → ℝ}

/-- A single operator on the original physical variation for all
harmonics in the marked chart. -/
def flightFrameWardRead (C : StationRankCone D B θ u v H)
    (h : Source) (j : ModeIndex) (q : QuotientPoint) : ℝ :=
  let E := C.P.realize hχ C.hz
  let a := D.bondi θ b q
  if j.type = .odd then stationProbeCurl E modes j h.1 a
  else flightFrameWardEven C.P hχ C.hz modes j h a

theorem flight_frame_ward_read {C : StationRankCone D B θ u v H}
    {w : Label} {Z : ModeIndex → QuotientPoint → ℝ}
    (h : C.MasterRead (amplitude c.hbar w) Z) (j : ModeIndex)
    (q : QuotientPoint) (ht : 0 ≤ q.1) (hb : q.1+q.2 ≤ b) (hr : 0 < q.2) :
    Z j q = flightFrameWardRead C (faceWardVariation (C.P.realize hχ C.hz) w) j q := by
  obtain ⟨w',hw,J,R,A,hR,hA,hField,V,hZ⟩ := h
  have hEq : w' = w := stationWardLabel c.quantum hw
  subst w'
  have hL := C.inside q ht hb hr.le
  have hRadius := (C.chart.interior q ht hb hr).2.2.1
  have ha : D.bondi θ b q ∈ C.L.positive := ⟨hL.1,hL.2,hRadius⟩
  rw [hZ,← hField]
  by_cases hj : j.type = .odd
  · simp only [flightFrameWardRead,SeedMasterMove.wave,hj,ite_true]
    exact ((C.P.stationProbeLeaf hχ C.hz hR hA V modes j hj) (C.L.patch hχ C.hz ha)).symm
  simp only [flightFrameWardRead,hj,ite_false]
  exact flight_frame_ward_even C.P hχ C.hz hR hA V modes j hj C.L ha

/-- The cut formula has a regular zero-axis representative even
though its individual terms contain powers of the inverse radius. -/
theorem flight_frame_ward_representative (C : StationRankCone D B θ u v H)
    {w : Label} (hw : Annular (amplitude c.hbar w)) (j : ModeIndex) :
    ∃ Y : QuotientPoint → ℝ,
      (∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 → ContDiffAt ℝ 1 Y q) ∧
      (∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 Y (t,0) ∧ Y (t,0) = 0) ∧
      ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
        Y q = flightFrameWardRead C (faceWardVariation (C.P.realize hχ C.hz) w) j q := by
  obtain ⟨w',he,J,R,A,hR,hA,hField,V,_⟩ := C.ward _ hw
  let Z := fun j q => V.wave true modes j (D.bondi θ b q)
  have h : C.MasterRead (amplitude c.hbar w) Z := ⟨w',he,J,R,A,hR,hA,hField,V,rfl⟩
  obtain ⟨Y,hy,h₀,hz⟩ := h.regularRepresentative j
  exact ⟨Y,hy,h₀,fun q ht hb hr => (hz q ht hb hr).trans
    (flight_frame_ward_read h j q ht hb hr)⟩

end QG.Scalar.Fields
