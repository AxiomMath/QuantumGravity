import QG.Scalar.Measurements.Stations.Writing.StationGrazingCommute
import QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
import QG.Scalar.Measurements.Stations.Writing.StationCountReached

/-! Residual Weyl commutation for a returned grazing cut. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.StationFlags
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)
open private physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private stationPull_apply stationPull_commute stationPull_symm stationOrdinary_commute
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {T : OscFrame w ι} {g : AxisIndex ι → Amp} {U : Unitary x.H x.H}
  {P A : Op x.H} {K : ℝ}

/-- An ordinary Weyl displacement orthogonal to every returned axis commutes
with the returned number-cut quadrature. -/
theorem stationGrazingResidual
    (hU : ∀ j (t : ℝ) v, w.W (t • axis T j) (U v) = U (x.F.D (t • g j) v))
    (hg : ∀ j, Amplitude (g j))
    (hP : ∀ a z, P (T.V a z) = if (∑ i, (a i : ℝ)) ≤ K then T.V a z else 0)
    {u : ι → Bool → ℝ} (hA : PilotSettings.linearCut T u K P A)
    {r : Amp} (hr : Amplitude r) (hOrth : ∀ j, (pairAmp (g j) r).im = 0) :
    Commute (unitaryOp ((originalSectors x).displacement r)) (pullOp U A) := by
  let R := unitaryOp ((originalSectors x).displacement r)
  have hPull (j : AxisIndex ι) (t : ℝ) :
      pullOp U (unitaryOp (w.W (t • axis T j))) =
        unitaryOp ((originalSectors x).displacement (t • g j)) := by
    have hW : x.F.D (t • g j) = (originalSectors x).displacement (t • g j) :=
      physicalWeyl_eq x.F (amplitude_smul (t : ℂ) (hg j))
    apply ContinuousLinearMap.ext
    intro v
    rw [stationPull_apply]
    change U.symm (w.W (t • axis T j) (U v)) =
      (originalSectors x).displacement (t • g j) v
    rw [hU j t v, U.symm_apply_apply, hW]
  have hAxis (j : AxisIndex ι) (t : ℝ) :
      Commute (pullOp U.symm R) (unitaryOp (w.W (t • axis T j))) := by
    have h := (stationOrdinary_commute (originalSectors x) (hg j) hr (hOrth j) t 1).symm
    rw [one_smul, ← hPull j t] at h
    have hBack (B : Op x.H) : pullOp U.symm (pullOp U B) = B := by
      simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm U.symm B
    simpa only [R, hBack] using stationPull_commute U.symm h
  have hCut := stationGrazingCommute hP hA (pullOp U.symm R) fun i => by
    simpa [StationFlags.axis] using And.intro (hAxis (i, false)) (hAxis (i, true))
  simpa only [R, stationPull_symm] using stationPull_commute U hCut

end QG.Scalar.Measurements.Stations
