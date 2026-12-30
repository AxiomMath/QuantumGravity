import QG.Scalar.Measurements.Stations.Writing.StationGrazingCommute
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

/-! Commutation with the lift of a returned grazing cut. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open QG.Canonical.StationFlags
open private stationPull_apply stationPull_commute stationPull_symm
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra

set_option autoImplicit false

/-- An operator commuting with the lifted returned Weyl lines also commutes
with the lifted number-cut quadrature, for any spectator. -/
theorem stationCopyGrazing {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {T : OscFrame w ι} {g : AxisIndex ι → Amp}
    {U : Unitary x.H x.H} {P A : Op x.H} {K : ℝ}
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    {u : ι → Bool → ℝ} (hA : Canonical.PilotSettings.linearCut T u K P A)
    {V Y : Hilbert} (J : Split x.H V Y) (B : Op Y)
    (hw : ∀ j (t : ℝ), Commute B (J.left.pull (unitaryOp (x.F.D (t • g j))))) :
    Commute B (J.left.pull (pullOp U A)) := by
  have hPull (j : AxisIndex ι) (t : ℝ) :
      pullOp U (unitaryOp (w.W (t • axis T j))) = unitaryOp (x.F.D (t • g j)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [stationPull_apply]
    change U.symm (w.W (t • axis T j) (U v)) = x.F.D (t • g j) v
    rw [hU j t v, U.symm_apply_apply]
  have hBack (C : Op x.H) : pullOp U.symm (pullOp U C) = C := by
    simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm U.symm C
  apply eq_of_slices J
  intro a b
  rw [slice_right, slice_left]
  have hAxis (j : AxisIndex ι) (t : ℝ) :
      Commute (pullOp U.symm (slice J B a b)) (unitaryOp (w.W (t • axis T j))) := by
    have h : Commute (slice J B a b) (unitaryOp (x.F.D (t • g j))) := by
      change _ * _ = _ * _
      simpa only [slice_left, slice_right] using
        congrArg (fun C : Op Y => slice J C a b) (hw j t).eq
    rw [← hPull j t] at h
    simpa only [hBack] using stationPull_commute U.symm h
  have hCut := stationGrazingCommute hP hA (pullOp U.symm (slice J B a b)) fun i => by
    simpa [Canonical.StationFlags.axis] using And.intro (hAxis (i, false)) (hAxis (i, true))
  simpa only [stationPull_symm] using (stationPull_commute U hCut).eq

end QG.Scalar.Measurements.Stations
