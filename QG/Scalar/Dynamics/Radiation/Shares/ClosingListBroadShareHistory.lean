import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSharePass
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareSum
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePath

/-! Share expansions and the coefficient sums for the history of reached centres. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition hiding duration
open private annular_add from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp} {B : Shear c}
    {X : Realized c} {f : Factors X} {S : Sectors X.H} {s : History}
    {P : (ℕ → Amp) → Prop}

theorem broad_share_history (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b)
    (hK : ∀ {p z}, P p → BroadEntry c L b p → Annular (amplitude c.hbar z) → P (broadKick B L b z p))
    (hTurn : BroadShareTurns C w δ a f S L b P) (hWait : BroadShareWaits C w W δ a f S L b P)
    (hz : ∀ z ∈ s, Annular (amplitude c.hbar z.1)) (hP : P x)
    (hx : BroadShareExpansion c W δ a L b x u v) :
    ∃ y z v', P y ∧ BroadShareExpansion c W δ a L b y z v' ∧
      BroadHistory f S B L b s (broadFrameLabel c L x) (broadFrameLabel c L y) ∧
      z = freeFlight (duration s) u + ((dated s).map (fun a => freeFlight a.2 (amplitude c.hbar a.1))).sum ∧
      BroadShareSum C w B L (fun n => broadShare W δ a (L n) (b n)) s u v z v' := by
  have hb := hs.2.mono_right nhdsWithin_le_nhds
  induction s generalizing x u v with
  | nil =>
    refine ⟨x, u, v, hP, hx, EventuallyEq.rfl, ?_, BroadShareSum.nil C w B L _ u v⟩
    simp [dated, duration, freeFlight_zero]
  | cons head s ih =>
    obtain ⟨z, T⟩ := head
    have hz₀ := hz (z, T) (by simp)
    obtain ⟨p, j, A, hA, hTop, hm, hp, hpP, hpMotion⟩ := hTurn hP hx.entry false
    have hpEntry := hp.entry hw hs.1 hx.entry
    have hKick := hpEntry.kick B z hs.1 hb
    obtain ⟨q, j', A', hA', hTop', hm', hq, hqP, hqMotion⟩ :=
      hTurn (hK hpP hpEntry hz₀) hKick true
    have hImpulse := hx.impulse hp hq hz₀ hw hW hδ ha hs hA hTop hm hA' hTop' hm'
    obtain ⟨x', q', hx'P, hx'Entry, hWaitMotion, hWaitPrice, hWaitSmall, hWaitCoeff⟩ :=
      hWait hqP hImpulse T
    have hNext := (hImpulse.flight T).increment hx'Entry hWaitPrice hWaitSmall
    obtain ⟨y, u', v', hyP, hy, hHistory, he, hSum⟩ :=
      ih (fun a ha => hz a (List.mem_cons_of_mem _ ha)) hx'P hNext
    refine ⟨y, u', v', hyP, hy, ?_, ?_, ?_⟩
    · exact ⟨broadFrameLabel c L p, broadFrameLabel c L (broadKick B L b z p),
        broadFrameLabel c L q, broadFrameLabel c L x',
        (hpEntry.labels hs.1 hb W).1.centre, (hKick.labels hs.1 hb W).1.centre,
        hpEntry.kick_eq B z hs.1, hpMotion, hqMotion, hWaitMotion, hHistory⟩
    · rw [he]
      simp only [dated, duration, List.map_cons, List.sum_cons, freeFlight_add_time,
        freeFlight_add_amp, add_assoc]
    · exact broad_share_cons hs.1 (annular_add hx.linear hz₀) hWaitCoeff hSum

end QG.Scalar.Dynamics.Radiation
