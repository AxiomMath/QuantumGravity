import QG.Scalar.Dynamics.Einstein.Transport.OrbitTrackExtract
import QG.Scalar.Dynamics.Einstein.Transport.OrbitIdle
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitStepSelect
import QG.Scalar.Dynamics.Einstein.Transport.OrbitMarkedImpulse

/-! A strict extraction from every moving mark. Restrict first to
a fixed prefix length. After the last live wait, the final cut
and both readings are repeated without a further physical test. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound xNorm_nonneg xNorm_zero xNorm_add_le xNorm_eq_of_ae x_zero)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp amplitude_norm_of_X)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y z : ℕ → Amp}

open Canonical.RadialDelay (Windows)
open private marked_length from QG.Scalar.Dynamics.Einstein.Fluctuations.FittedMarks
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

variable {T : History → Tangent} {f : Factors x} {A : Shear c} {S : Sectors x.H}
    {W : Windows}

private theorem orbit_mark_length {N : ℕ} (hLen : ∀ n, (h n).length ≤ N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ j : ℕ, ∀ n, (h (φ n)).length = j := by
  have hOften : ∃ j : Fin (N+1), ∃ᶠ n in atTop, (h n).length = (j : ℕ) := by
    by_contra hNone
    have hEv : ∀ᶠ n in atTop, ∀ j : Fin (N+1), (h n).length ≠ (j : ℕ) :=
      eventually_all.mpr fun j => not_frequently.mp fun hj => hNone ⟨j,hj⟩
    obtain ⟨n,hn⟩ := hEv.exists
    exact hn ⟨_,Nat.lt_succ_of_le (hLen n)⟩ rfl
  obtain ⟨j,hj⟩ := hOften
  obtain ⟨φ,hφ,hj'⟩ := extraction_of_frequently_atTop hj
  exact ⟨φ,hφ,j,hj'⟩

/-- Extract the orbit when the opening and each live wait preserve a predicate on the
retained scale and bare labels. The idle waits carry the same data forward. -/
theorem extracted_orbits_of_reached (start : OrbitOpening f A S)
    (hU : Canonical.GoodFamily e U) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop)
    (hZero : ∀ {L : ℕ → ℝ}, Tendsto L atTop atTop → (∀ n, 0 < L n) → P L (fun _ => 0))
    (hNext : ∀ {L : ℕ → ℝ} {d h : ℕ → History} {i : ℕ} {y : ℕ → Amp},
      Tendsto L atTop atTop → ∀ hl : ∀ n, 0 < L n,
      (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) → (∀ n, i < (h n).length) →
      P L (fun n => toAmp c (y n)) → BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n)) →
      let a := fun n => y n + energyData c ((h n)[i]?.getD (0,0)).1
      OrbitFit c L a (fun n => Canonical.restart e (h n) i) →
      BroadEntry c L (fun _ => 1) (fun n => toAmp c (a n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℕ → Amp,
        P (L ∘ φ) (fun n => toAmp c (z n)) ∧
        BroadEntry c (L ∘ φ) (fun _ => 1) (fun n => toAmp c (z n)) ∧
        OrbitSuccessor e T f A S (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ) i (a ∘ φ) z) :
    ExtractedOrbits e T f A S U := by
  intro N hN L d h hL hl hd hm
  have hLen (n : ℕ) : (h n).length ≤ N := (marked_length (hm n)).trans_eq (hN _ (hd n))
  obtain ⟨θ,hθ,j,hj⟩ := orbit_mark_length hLen
  let reached (φ : ℕ → ℕ) (_ : ℕ) (y : ℕ → Amp) :=
    P (L ∘ θ ∘ φ) (fun n => toAmp c (y n)) ∧
      BroadEntry c (L ∘ θ ∘ φ) (fun _ => 1) (fun n => toAmp c (y n))
  suffices hTrack : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      RegularTrack e T f A S N (L := L ∘ θ ∘ φ) (fun n => hl (θ (φ n))) (h ∘ θ ∘ φ)
        (TerminalOrbit e f S (L ∘ θ ∘ φ) (h ∘ θ ∘ φ)) by
    obtain ⟨φ,hφ,track⟩ := hTrack
    exact ⟨θ ∘ φ,hθ.comp hφ,track⟩
  refine orbit_track_extract (h := h ∘ θ) start (fun n => hLen (θ n))
    (hL.comp hθ.tendsto_atTop) (fun n => hl (θ n)) reached ?_ ?_
  · intro φ hφ
    simp only [reached,toAmp_zero]
    exact ⟨hZero (hL.comp (hθ.comp hφ).tendsto_atTop) (fun n => hl (θ (φ n))),
      BroadEntry.zero _ _ _⟩
  · intro φ hφ i _ y ⟨hReached,hBroad⟩ hy p V hCut hRead
    have hScale := hL.comp (hθ.comp hφ).tendsto_atTop
    by_cases hi : i < j
    · have hd' (n : ℕ) := hd (θ (φ n))
      have hm' (n : ℕ) := hm (θ (φ n))
      have hi' (n : ℕ) : i < (h (θ (φ n))).length := by rw [hj]; exact hi
      have hKick := hy.kick hU hScale hd' hm' i
      have hEntry := orbit_entry_kick hBroad (orbit_marked_impulses hU hScale hd' hm' i)
      obtain ⟨ψ,hψ,z,hReached',hBroad',hStep⟩ := hNext hScale
        (fun n => hl (θ (φ n))) hd' hm' hi' hReached hBroad hKick hEntry
      exact ⟨ψ,hψ,z,⟨hReached',hBroad'⟩,hStep⟩
    · have hi' (n : ℕ) : (h (θ (φ n))).length ≤ i := (hj _).trans_le (le_of_not_gt hi)
      exact ⟨id,strictMono_id,y,⟨hReached,hBroad⟩,orbit_idle_successor hScale hi' hy hCut hRead⟩

/-- The remaining signed estimates concern a single live wait with
a fixed positive lower bound at one label order. -/
theorem extracted_orbits_of_upper_steps (he : OrbitStability e) (directions : OrbitDirections e T)
    (start : OrbitOpening f A S) (pair : OrbitSoftPair f A S W) (clock : SoftOrbitFlight f S W.stage)
    (hU : Canonical.GoodFamily e U) (upper : OrbitUpperSteps e T f A S W U) :
    ExtractedOrbits e T f A S U := by
  refine extracted_orbits_of_reached start hU (fun _ _ => True) (fun _ _ => trivial) ?_
  intro L d h i y hL hl hd hm hi _ _ a hFit hEntry
  obtain ⟨φ,hφ,z,hBroad,hStep⟩ :=
    orbit_step_select he directions pair clock hU upper hL hl hd hm hi hFit hEntry
  exact ⟨φ,hφ,z,trivial,hBroad,hStep⟩

end QG.Scalar.Dynamics.Einstein
