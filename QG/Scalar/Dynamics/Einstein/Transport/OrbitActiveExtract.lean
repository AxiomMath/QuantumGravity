import QG.Scalar.Dynamics.Einstein.Transport.OrbitNext
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLiveTrack

/-! `sp:II:dy:fit-theorem`. At a live wait pass to a convergent restart and a convergent
signed date. Use the two installed free comparisons or one active clock, then carry the
reached predicate back to the next physical entrance. -/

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
open Scattering (TrialOnsets)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}
variable {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

variable (hF : X.F = S.fock c.hbar)
    (hOrder : QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn X.F.energy f.radial.symm univ 1 1)
    (hw : TrialOnsets w) (low : SoftOrbitFlight f S w.stage) (cone : OrbitConeFlight f S w)
    (turns : OrbitTurns f A S P) (reach : OrbitReach A w U P)
    (clock : OrbitActiveClock e f A S w P) (observe : OrbitObservation e f A S P)
    (transport : OrbitTransport e T) (hU : Canonical.GoodFamily e U)

include hF hOrder hw low cone turns reach clock observe transport hU

theorem orbit_clock_next (hL : Tendsto L atTop atTop)
    (b : OrbitRestart e U L d h i a u t) (start : OrbitStart f A S hl a q R) (hq : P L q) :
    OrbitNext e T f A S P hl h i a := by
  have hCompact := orbit_particle_net A hL hl b.fit.fitted start.input b.smooth (b.close 2) start.fit
  obtain ⟨φ,hφ,hRange⟩ := orbit_clock_range hw hL start.entry hCompact
  refine OrbitNext.pull hφ ?_
  have hL' := hL.comp hφ.tendsto_atTop
  have b' := b.subseq hφ
  have start' := start.subseq hφ
  have hq' := reach.subseq hq hφ
  rcases hRange with ⟨free,hz⟩ | active
  · exact free.next low cone turns reach hL' transport.directions hU b' start' hq' hz
  obtain ⟨ψ,hψ,p,W,hp,flight⟩ :=
    active.flight clock transport reach hF hOrder hL' b' start' hq'
  refine OrbitNext.pull hψ ?_
  exact flight.next hF hOrder turns reach observe (hL'.comp hψ.tendsto_atTop)
    transport hU (b'.subseq hψ) (start'.subseq hψ) hp

theorem extracted_orbits_of_active (opening : OrbitOpening f A S) :
    ExtractedOrbits e T f A S U := by
  refine extracted_orbits_of_reached opening hU P reach.zero ?_
  intro L d h i y hL hl hd hm hi hy hBroad a hFit hEntry
  have hKick := reach.kick hL hl hd hm hi hy hBroad
  obtain ⟨φ,u,t,hφ,b⟩ := orbit_restart transport.stable hU hd hm hi hFit
  have hL' := hL.comp hφ.tendsto_atTop
  have entry := hEntry.subseq hφ.tendsto_atTop
  have hSize := b.kick_size A hL' (fun n => hl (φ n)) transport.cap entry
  obtain ⟨ψ,hψ,q,R,hq,start⟩ := turns.forward (a := a ∘ φ) hL'
    (fun n => hl (φ n)) (reach.subseq hKick hφ) entry hSize
  change OrbitNext e T f A S P hl h i a
  refine OrbitNext.pull (hφ.comp hψ) ?_
  exact orbit_clock_next hF hOrder hw low cone turns reach clock observe transport hU
    (hL'.comp hψ.tendsto_atTop) (b.subseq hψ) start hq

end QG.Scalar.Dynamics.Einstein
