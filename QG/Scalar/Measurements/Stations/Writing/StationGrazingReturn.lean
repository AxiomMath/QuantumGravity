import QG.Scalar.Measurements.Stations.Readout.StationReturn

/-! Match the ordinary and physical actions of the full endpoint frame. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Approximation
open QG.Canonical.StationFlags QG.Scalar.Fields

set_option autoImplicit false

/-- Matching the two plane actions on their full carriers gives one
unitary intertwining every endpoint axis. -/
theorem stationGrazingReturn {c : Constants} {x : Realized c} {w : Field x}
    (a : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S basis)
    {n : ℕ} (T : OscFrame w (Fin n)) (g : AxisIndex (Fin n) → Amp)
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true))) :
    ∃ U : Unitary x.H x.H, ∀ j (t : ℝ) v,
      w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v) := by
  obtain ⟨U, hU⟩ := stationPlane_match_infinite (ordinaryPlane S hg)
    (physicalPlane a S basis hx w T.skew) (stationPlane_ordinary_infinite S basis hg)
    (stationPlane_physical_infinite a S basis hx w T.skew)
  have hF : x.F.D = S.displacement := by
    unfold Realized.F
    rw [hx]
    rfl
  refine ⟨U, ?_⟩
  rintro ⟨i, s⟩ t v
  rw [hF]
  cases s
  · have h := hU (WithLp.toLp 2 (EuclideanSpace.single i t, 0)) v
    change w.W (planeAmp T.q T.p _) (U v) =
      U (S.displacement (planeAmp (fun j => g (j,false)) (fun j => g (j,true)) _) v) at h
    rw [planeAmp_q_axis, planeAmp_q_axis] at h
    simpa only [QG.Canonical.StationFlags.axis, Bool.false_eq_true, ite_false] using h
  · have h := hU (WithLp.toLp 2 (0, EuclideanSpace.single i t)) v
    change w.W (planeAmp T.q T.p _) (U v) =
      U (S.displacement (planeAmp (fun j => g (j,false)) (fun j => g (j,true)) _) v) at h
    rw [planeAmp_p_axis, planeAmp_p_axis] at h
    simpa only [QG.Canonical.StationFlags.axis, ite_true] using h

end QG.Scalar.Measurements.Stations
