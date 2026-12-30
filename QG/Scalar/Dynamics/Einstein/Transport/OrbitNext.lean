import QG.Scalar.Dynamics.Einstein.Transport.OrbitTurns
import QG.Scalar.Dynamics.Einstein.Transport.OrbitReached
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSize

/-! Retain the same reached predicate through the clock and the last inverse change. -/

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
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

def OrbitNext (e : Canonical.Background X) (T : History → Tangent) (f : Factors X)
    (A : Shear c) (S : Sectors X.H) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (h : ℕ → History) (i : ℕ) (a : ℕ → Amp) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → Amp,
    P (L ∘ φ) (fun n => toAmp c (z n)) ∧
    BroadEntry c (L ∘ φ) (fun _ => 1) (fun n => toAmp c (z n)) ∧
    OrbitSuccessor e T f A S (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i (a ∘ φ) z

theorem OrbitNext.pull {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (step : OrbitNext e T f A S P (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i (a ∘ φ)) :
    OrbitNext e T f A S P hl h i a := by
  obtain ⟨ψ,hψ,z,hP,hEntry,next⟩ := step
  exact ⟨φ ∘ ψ,hφ.comp hψ,z,hP,hEntry,next⟩

theorem OrbitReturn.next (finish : OrbitReturn f A S hl p x V)
    (reach : OrbitReach A w U P) (hL : Tendsto L atTop atTop) (hx : P L x)
    (step : OrbitSuccessor e T f A S hl h i a
      (fun n => toEnergy c (responseUndo A (L n) (x n)))) :
    OrbitNext e T f A S P hl h i a :=
  ⟨id,strictMono_id,_,reach.undo hL hl hx finish.entry,
    orbit_entry_energy (orbit_bounded_undo A hL hl finish.entry),step⟩

theorem OrbitFreeRange.next (free : OrbitFreeRange c w L q)
    (low : SoftOrbitFlight f S w.stage) (cone : OrbitConeFlight f S w)
    (turns : OrbitTurns f A S P) (reach : OrbitReach A w U P)
    (hL : Tendsto L atTop atTop) (directions : OrbitDirections e T)
    (hU : Canonical.GoodFamily e U) (b : OrbitRestart e U L d h i a u t)
    (start : OrbitStart f A S hl a q R) (hq : P L q)
    (hz : ∀ m, Tendsto (fun n => xNorm m (toEnergy c (q n))) atTop (𝓝 0)) :
    OrbitNext e T f A S P hl h i a := by
  let s (n : ℕ) := waitTime (h n) i
  obtain ⟨B,hB⟩ := orbit_wait_bounded e hU i
  have hp := reach.free hL hl hq start.entry free s
    ⟨B,.of_forall fun n => hB _ (b.member n) _ (b.marked n)⟩
  obtain ⟨hEntry,hEnergy⟩ := orbit_entry_flight start.entry s
  have hSize : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (freeFlight (s n) (q n))) ≤ 1/2 := by
    filter_upwards [(hz 0).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
    simpa only [hEnergy,xNorm_zero_eq_normAmp,normAmp_flight] using hn
  obtain ⟨φ,hφ,x,V,hx,finish⟩ := turns.backward hL hl hp hEntry hSize
  have hL' := hL.comp hφ.tendsto_atTop
  have b' := b.subseq hφ
  refine OrbitNext.pull hφ (finish.next reach hL' hx ?_)
  exact (free.subseq hφ).step low cone hL' directions hU b'.member b'.marked b'.live b'.fit
    (start.subseq hφ) finish (fun m => (hz m).comp hφ.tendsto_atTop)

theorem OrbitHighFlight.next
    (flight : OrbitHighFlight e f A S hl (fun n => waitTime (h n) i) q p W u t)
    (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (turns : OrbitTurns f A S P) (reach : OrbitReach A w U P)
    (observe : OrbitObservation e f A S P) (hL : Tendsto L atTop atTop)
    (transport : OrbitTransport e T) (hU : Canonical.GoodFamily e U)
    (b : OrbitRestart e U L d h i a u t) (start : OrbitStart f A S hl a q R)
    (hp : P L p) : OrbitNext e T f A S P hl h i a := by
  have readout := flight.reading hF hOrder w hL transport.cap b start observe hp
  have hSize := flight.exit_size hF hOrder w hL transport.cap b start
  obtain ⟨φ,hφ,x,V,hx,finish⟩ := turns.backward hL hl hp flight.entry hSize
  have hL' := hL.comp hφ.tendsto_atTop
  refine OrbitNext.pull hφ (finish.next reach hL' hx ?_)
  exact (flight.subseq hφ).step hF hOrder w hL' transport hU (b.subseq hφ)
    (start.subseq hφ) finish (fun hu => (readout hu).subseq hφ (.of_forall fun n => (hl n).le))

end QG.Scalar.Dynamics.Einstein
