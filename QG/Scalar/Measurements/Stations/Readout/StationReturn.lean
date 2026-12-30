import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneMatch
import QG.Scalar.Measurements.Stations.QuantumFields.StationPlaneWeyl

/-! The laboratory return identification for the actual finite station group. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Approximation
open QG.Canonical.StationFlags QG.Canonical.Stations QG.Scalar.Fields

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- Identify the actual selected physical Weyl axes with their ordinary
returned axes while preserving every bounded equipment observable. -/
theorem stationReturn_exists (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis)
    (lab : Apparatus x) (S : History → Tangent) (z : Label) {L : ℝ} (hL : 0 < L) (t : ℝ)
    (T : OscFrame w ι) (I : Finset ι) :
    Nonempty (Return lab T I (returnedGroup w S z L t T I)) := by
  let n := Fintype.card ↥I
  let e : ↥I ≃ Fin n := Fintype.equivFin _
  let G := returnedGroup w S z L t T I
  let q (i : Fin n) := T.q (e.symm i).val
  let p (i : Fin n) := T.p (e.symm i).val
  let q' (i : Fin n) := G 0 (e.symm i,false)
  let p' (i : Fin n) := G 0 (e.symm i,true)
  have hPhysical : Shift q p := by
    refine ⟨fun i => T.skew.1 _, fun i j => ?_⟩
    have h := T.skew.2 (e.symm i).val (e.symm j).val
    refine ⟨h.1, h.2.1, ?_⟩
    by_cases he : i = j
    · simpa only [q, p, ite_eq_left he, ite_eq_left (congrArg (fun i => (e.symm i).val) he)]
        using h.2.2
    · have hn : (e.symm i).val ≠ (e.symm j).val :=
        fun he' => he (e.symm.injective (Subtype.ext he'))
      simpa only [q, p, ite_eq_right he, ite_eq_right hn] using h.2.2
  have hReturned : Shift q' p' := by
    have h := stationReturnedGroup_shift S z hL t T I
    refine ⟨fun i => h.1 _, fun i j => ?_⟩
    have hs := h.2 (e.symm i) (e.symm j)
    refine ⟨hs.1, hs.2.1, ?_⟩
    by_cases he : i = j
    · simpa only [q', p', ite_eq_left he, ite_eq_left (congrArg e.symm he)] using hs.2.2
    · simpa only [q', p', ite_eq_right he, ite_eq_right (fun h => he (e.symm.injective h))] using hs.2.2
  let A := ordinaryPlane sectors hReturned
  let B := physicalPlane a sectors basis hx w hPhysical
  obtain ⟨U,hU⟩ := stationPlane_match_infinite A B
    (stationPlane_ordinary_infinite sectors basis hReturned)
    (stationPlane_physical_infinite a sectors basis hx w hPhysical)
  have hF : x.F.D = sectors.displacement := by
    unfold Realized.F
    rw [hx]
    rfl
  apply stationReturn_lift lab T I G U
  rintro ⟨i, s⟩ d v
  cases s
  · have h := hU (WithLp.toLp 2 (EuclideanSpace.single (e i) d, 0)) v
    change w.W (planeAmp q p _) (U v) = U (sectors.displacement (planeAmp q' p' _) v) at h
    rw [planeAmp_q_axis, planeAmp_q_axis] at h
    simpa only [QG.Canonical.StationFlags.axis, Bool.false_eq_true, ite_false, q, q', G, e.symm_apply_apply, hF] using h
  · have h := hU (WithLp.toLp 2 (0, EuclideanSpace.single (e i) d)) v
    change w.W (planeAmp q p _) (U v) = U (sectors.displacement (planeAmp q' p' _) v) at h
    rw [planeAmp_p_axis, planeAmp_p_axis] at h
    simpa only [QG.Canonical.StationFlags.axis, ite_true, p, p', G, e.symm_apply_apply, hF] using h

end QG.Scalar.Measurements.Stations
