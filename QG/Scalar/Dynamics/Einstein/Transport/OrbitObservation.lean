import QG.Scalar.Dynamics.Einstein.Transport.OrbitHighFlight

/-! `sp:II:qu:calibration` and `sp:II:dy:high`. The two physical prices at the last
particle label of a positive step. They are needed only on a constant strict-cone margin.
Calibration is compared with the inverse shear, and the scalar with energy at the same
limit. -/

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
open QG.Scalar.Geometry (AmpCore)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

def OrbitObservation (e : Canonical.Background X) (f : Factors X) (A : Shear c)
    (S : Sectors X.H) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
    P L p → BroadEntry c L (fun _ => 1) p → OrbitGap c p →
    AmpCore c v → xNorm 6 v ≤ e.bound * e.small →
    xNorm 2 (QG.Scalar.Laboratory.newtonStrongCentre c v) ≤ 1/4 →
    Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) - v)) atTop (𝓝 0) →
    ∃ (r grad : ℕ → Amp) (a : ℕ → ℝ),
      FittedCentre c L r ∧ CalibrationApprox f S L (fun n => toEnergy c (p n)) r ∧
      Tendsto (fun n => normAmp (r n - toEnergy c (responseUndo A (L n) (p n)))) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ScalarModel.X 2 (grad n)) ∧ subpower atTop L (fun n => xNorm 2 (grad n)) 0 ∧
      (∃ k, ∀ᶠ n in atTop, BroadTimeBand f S (L n) 1 (toEnergy c (p n)) (grad n) (a n) k) ∧
      Tendsto a atTop (𝓝 (e.E v))

theorem OrbitHighFlight.reading
    (flight : OrbitHighFlight e f A S hl (fun n => waitTime (h n) i) q p W u t)
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (w : Windows) (hL : Tendsto L atTop atTop) (cap : OrbitCap e)
    (b : OrbitRestart e U L d h i a u t) (start : OrbitStart f A S hl a q R)
    (observe : OrbitObservation e f A S P) (reach : P L p) (hu : 0 < xNorm 6 u) :
    OrbitReading f S L (fun n => toEnergy c (p n)) (fun _ => e.flow u t) (fun _ => e.E u) := by
  let y n := toEnergy c (responseUndo A (L n) (p n))
  have hv := b.exit hu
  have hLimit := (flight.positive hu).2
  have hGap := start.gap hF hOrder w hL b hu flight.entry flight.cut hv hLimit
  have hUndo := orbit_bounded_undo A hL hl flight.entry
  have hy : FittedCentre c L y := (orbit_entry_labels w hL hUndo).1
  have hCore := orbit_limit_core hy (orbit_entry_energy hUndo) hv hLimit
  obtain ⟨hSize,hEnergy,_⟩ :=
    (e.evolution u (xNorm 6 u) b.smooth le_rfl ⟨hu,b.size⟩).2.2 t ((le_div_iff₀ hu).mpr b.time)
  have hBound := hSize.trans (mul_le_mul_of_nonneg_left b.size (zero_le_one.trans e.positive.2.2.2.1))
  obtain ⟨r,grad,s,hr,hCal,hR,hGrad,hSmall,hBand,hE⟩ :=
    observe hL hl reach flight.entry hGap hCore hBound ((cap b.smooth b.size).2 hu b.time) hLimit
  refine ⟨r,grad,s,(orbit_entry_labels w hL flight.entry).1,hr,hCal,hGrad,hSmall,hBand,?_,?_⟩
  · rw [hEnergy] at hE
    simpa only [sub_self] using hE.sub_const (e.E u)
  · have hY : Tendsto (fun n => normAmp (y n - e.flow u t)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Real.sqrt_nonneg _)
        (fun n => (amplitude_norm_of_order (x_sub (hy.smooth n 2) (hv 2))).2) hLimit
    have hSum := hR.add hY
    rw [add_zero] at hSum
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSum
    simpa only [sub_add_sub_cancel,xNorm_zero_eq_normAmp] using xNorm_add_le
      (x_sub (hr.smooth n 0) (hy.smooth n 0)) (x_sub (hy.smooth n 0) (hv 0))

/-- A signed clock with fixed-test convergence supplies the whole
successor. At zero the two first graph orders replace any separate
exit estimate, calibration or clock reading. -/
theorem OrbitHighFlight.step
    (flight : OrbitHighFlight e f A S hl (fun n => waitTime (h n) i) q p W u t)
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (w : Windows) (hL : Tendsto L atTop atTop) (transport : OrbitTransport e T)
    (hU : Canonical.GoodFamily e U) (b : OrbitRestart e U L d h i a u t)
    (start : OrbitStart f A S hl a q R) (finish : OrbitReturn f A S hl p x V)
    (readout : 0 < xNorm 6 u → OrbitReading f S L (fun n => toEnergy c (p n))
      (fun _ => e.flow u t) (fun _ => e.E u)) :
    OrbitSuccessor e T f A S hl h i a
      (fun n => toEnergy c (responseUndo A (L n) (x n))) := by
  rcases (xNorm_nonneg 6 u).eq_or_lt with hu | hu
  · have hq := start.vanishing w hL b hu.symm
    have hp := orbit_flight_zero hF hOrder hL hl start.fit.fitted
      (orbit_entry_labels w hL flight.entry).1 flight.cut
      (by simpa only [xNorm_zero_eq_normAmp] using hq 0)
    exact orbit_small_step w hL transport.directions hU b.member b.marked b.live
      b.fit start finish flight.cut flight.bound (flight.small hu.symm) (hq 2) hp
  · obtain ⟨hAnn,hExit⟩ := flight.positive hu
    exact orbit_positive_step w hL transport hU b hu start finish flight.cut flight.bound
      hAnn hExit (readout hu)

end QG.Scalar.Dynamics.Einstein
