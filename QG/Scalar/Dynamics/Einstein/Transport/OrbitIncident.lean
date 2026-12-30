import QG.Scalar.Dynamics.Einstein.Transport.OrbitSmallStep
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightReverse
import QG.Scalar.Dynamics.Einstein.Transport.OrbitUndoEnergyNet
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFluxFloor

/-! Quantitative free-cone margins for the incident and outgoing
particle at a positive physical restart. The time-zero flight is
also the identity on every displaced column. -/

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
open QG.Scalar.Geometry (tangentId lower_X)
open private physicalWait_zero from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {s : ℕ → ℝ}

def OrbitGap (c : Constants) (q : ℕ → Amp) : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ n in atTop,
    η ≤ xNorm 0 (toEnergy c (q n))^2 - ‖flux (toEnergy c (q n))‖

theorem orbit_stationary_cut (f : Factors X) (S : Sectors X.H) (hL : Tendsto L atTop atTop)
    (q : ℕ → Amp) :
    CutExpansion S c.hbar L
      (fun n => particleFlight f S (L n) 0 (toEnergy c (q n)) (toEnergy c (q n))) (fun _ => tangentId) := by
  have hId : (fun n => particleFlight f S (L n) 0 (toEnergy c (q n)) (toEnergy c (q n))) =
      (fun _ => LinearIsometryEquiv.refl ℂ X.H.E) := by
    funext n
    apply LinearIsometryEquiv.ext
    intro v
    simp only [particleFlight,mul_zero,LinearIsometryEquiv.trans_apply,physicalWait_zero,
      LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hId]
  exact CutExpansion.exact (fun _ _ _ _ _ => rfl) (fun _ hv => hv) (fun _ hv => hv) hL

theorem OrbitStart.physical (start : OrbitStart f A S hl a q R)
    (hL : Tendsto L atTop atTop) (b : OrbitRestart e U L d h i a u t) :
    ∀ m, Tendsto (fun n => xNorm m (toEnergy c (responseUndo A (L n) (q n)) - u)) atTop (𝓝 0) := by
  refine orbit_exit_fit A hL hl start.entry (orbit_bounded_shear A hL hl start.input)
    start.fit b.smooth ?_
  refine (b.close 2).congr fun n => ?_
  rw [orbit_undo_kick A (hl n) (start.input.input.valid n)]
  exact xNorm_eq_of_ae _ ((toEnergy_toAmp c _).symm.sub EventuallyEq.rfl)

theorem OrbitStart.vanishing (start : OrbitStart f A S hl a q R)
    (w : Windows) (hL : Tendsto L atTop atTop) (b : OrbitRestart e U L d h i a u t)
    (hu : xNorm 6 u = 0) :
    ∀ m, Tendsto (fun n => xNorm m (toEnergy c (q n))) atTop (𝓝 0) := by
  have ha := orbit_norm_limit (fun n => b.fit.fitted.smooth n 6) (b.smooth 6) (b.close 6)
  rw [hu] at ha
  have hq := start.zero_of_fit w hL (squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => (lower_X (n := 2) (by decide) (b.fit.fitted.smooth n 6)).2) ha)
  exact orbit_entry_all_zero w hL start.entry (squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => (amplitude_norm_of_order (start.fit.fitted.smooth n 2)).2) hq)

theorem OrbitStart.gap (start : OrbitStart f A S hl a q R)
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (w : Windows) (hL : Tendsto L atTop atTop)
    (b : OrbitRestart e U L d h i a u t) (hu : 0 < xNorm 6 u)
    (hp : BroadEntry c L (fun _ => 1) p)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (s n)
      (toEnergy c (q n)) (toEnergy c (p n))) W)
    (hv : SmoothEnergy v)
    (hLimit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) - v))
      atTop (𝓝 0)) :
    OrbitGap c p := by
  have hFit := (orbit_entry_labels w hL hp).1
  exact orbit_flux_floor (fun n => (amplitude_norm_of_order (hFit.smooth n 0)).1)
    (orbit_undo_energy_net A w hL hl hp hv hLimit)
    (orbit_exit_floor hF hOrder w hL b hu start hp hFlight)

end QG.Scalar.Dynamics.Einstein
