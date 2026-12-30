import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightVacuum
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRadialZero
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRmsZero

/-! Transferring vanishing particle energy through the actual signed
flight. The vacuum approximation and two first graph orders suffice,
independently of any uniform growth bound on the fitted equation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096


theorem orbit_flight_zero {c : Constants} {x : Realized c} {S : Sectors x.H} {f : Factors x}
    {L t : ℕ → ℝ} {q p : ℕ → Amp} {W : ℕ → Tangent}
    (hF : x.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ 1 1)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hq : FittedCentre c L q) (hp : FittedCentre c L p)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (t n) (q n) (p n)) W)
    (hZero : Tendsto (fun n => normAmp (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp (p n)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hJoint,hClose⟩ := orbit_flight_vacuum hF hL hl hFlight
  have hVac := orbit_lab_zero hF hL hl hq hZero (fun _ => S.vac_norm)
    (JointColumn.vacuum S c.hbar hL)
  have hWait := orbit_radial_zero (f := f) (t := t) hL hOrder.1 hOrder.2 hVac
  refine orbit_rms_zero hL ?_ ?_ hClose hWait (orbit_lab_rms hF hL hl hp hJoint)
  · intro n
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,S.vac_norm]
  · intro n
    rw [LinearIsometryEquiv.norm_map,hv]

end QG.Scalar.Dynamics.Einstein
