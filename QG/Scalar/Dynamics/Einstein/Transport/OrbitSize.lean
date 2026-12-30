import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearLimit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitHighFlight

/-! The cap on the strong centre gives the unit window on the
actual incident and outgoing labels, before either colour is selected. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Laboratory (newton_energy_label newtonStrongCentre newton_strong_centre)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}

private theorem orbit_size_of_limit (hx : BroadEntry c L (fun _ => 1) x)
    (hv : ScalarModel.X 2 v) (hSize : xNorm 2 (newtonStrongCentre c v) ≤ 1/4)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (x n) - newtonStrongCentre c v))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n)) ≤ 1/2 := by
  have hX := ((newton_strong_centre c).choose_spec.2 hv).1
  filter_upwards [hLimit.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with n hn
  have hY := (newton_energy_label c 2 (hx.input.valid n) (hx.input.weighted n 3)).1
  have h := xNorm_add_le (x_sub hY hX) hX
  rw [sub_add_cancel] at h
  exact (lower_X (by decide : 0 ≤ 2) hY).2.trans
    (h.trans ((add_le_add hn hSize).trans (by norm_num)))

theorem OrbitRestart.kick_size (b : OrbitRestart e U L d h i a u t) (A : Shear c)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (cap : OrbitCap e)
    (hx : BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n))) :
    ∀ᶠ n in atTop, xNorm 0 (toEnergy c (scaleKickCentre A (L n) (toAmp c (a n)))) ≤ 1/2 := by
  refine orbit_size_of_limit (orbit_bounded_shear A hL hl hx) (b.smooth 2)
    (cap b.smooth b.size).1 (orbit_shear_limit A hL hl hx (b.smooth 2) ?_)
  exact (b.close 2).congr fun n => xNorm_eq_of_ae _
    ((toEnergy_toAmp c _).symm.sub EventuallyEq.rfl)

theorem OrbitHighFlight.exit_size
    (flight : OrbitHighFlight e f A S hl (fun n => waitTime (h n) i) q p W u t)
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (w : Windows) (hL : Tendsto L atTop atTop) (cap : OrbitCap e)
    (b : OrbitRestart e U L d h i a u t) (start : OrbitStart f A S hl a q R) :
    ∀ᶠ n in atTop, xNorm 0 (toEnergy c (p n)) ≤ 1/2 := by
  rcases (xNorm_nonneg 6 u).eq_or_lt with hu | hu
  · have hq := start.vanishing w hL b hu.symm
    have hp := orbit_flight_zero hF hOrder hL hl start.fit.fitted
      (orbit_entry_labels w hL flight.entry).1 flight.cut
      (by simpa only [xNorm_zero_eq_normAmp] using hq 0)
    simpa only [xNorm_zero_eq_normAmp] using
      hp.eventually_le_const (by norm_num : (0:ℝ) < 1/2)
  · exact orbit_size_of_limit flight.entry (b.exit hu 2) ((cap b.smooth b.size).2 hu b.time)
      (orbit_unshear_limit A hL hl flight.entry (b.exit hu 2) (flight.positive hu).2)

end QG.Scalar.Dynamics.Einstein
