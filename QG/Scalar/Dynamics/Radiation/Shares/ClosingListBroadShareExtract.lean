import QG.Scalar.Dynamics.Radiation.Shares.BroadShareSteps
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSharePass
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareSum
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadPassSubsequence
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadHistorySubsequence

/-! Select successive subsequences for the signed turns and waits of one history. -/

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

theorem broad_share_extract {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b)
    (hK : ∀ {φ p z}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p →
      Annular (amplitude c.hbar z) → P φ (broadKick B (L ∘ φ) (b ∘ φ) z p))
    (hTurn : ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ sign : Bool,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareTurn C w δ a f S (L ∘ φ ∘ ψ)
        (P (φ ∘ ψ)) (x ∘ ψ) sign)
    (hWait : ∀ {φ x u v}, StrictMono φ → P φ x →
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v → ∀ T : ℝ,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareWait C w W δ a f S (L ∘ φ ∘ ψ)
        (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u T)
    (hz : ∀ z ∈ s, Annular (amplitude c.hbar z.1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hP : P φ x)
    (hx : BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v) :
    ∃ (ψ : ℕ → ℕ) (y : ℕ → Amp) (z : Amp) (v' : ℕ → Amp), StrictMono ψ ∧ P (φ ∘ ψ) y ∧
      BroadShareExpansion c W δ a (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) y z v' ∧
      BroadHistory f S B (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) s
        (broadFrameLabel c (L ∘ φ ∘ ψ) (x ∘ ψ)) (broadFrameLabel c (L ∘ φ ∘ ψ) y) ∧
      z = freeFlight (duration s) u + ((dated s).map (fun a => freeFlight a.2 (amplitude c.hbar a.1))).sum ∧
      BroadShareSum C w B (L ∘ φ ∘ ψ)
        (fun n => broadShare W δ a (L (φ (ψ n))) (b (φ (ψ n)))) s u (v ∘ ψ) z v' := by
  have hSignal {σ : ℕ → ℕ} (hσ : StrictMono σ) : SmallSignal (L ∘ σ) (b ∘ σ) :=
    ⟨hs.1.comp hσ.tendsto_atTop, hs.2.comp hσ.tendsto_atTop⟩
  induction s generalizing φ x u v with
  | nil =>
    refine ⟨id, x, u, v, strictMono_id, hP, hx, EventuallyEq.rfl, ?_,
      BroadShareSum.nil C w B (L ∘ φ) _ u v⟩
    simp [dated, duration, freeFlight_zero]
  | cons head s ih =>
    obtain ⟨z, T⟩ := head
    have hz₀ := hz (z, T) (by simp)
    obtain ⟨ψIn, hψIn, p, j, A, hA, hTop, hm, hp, hpP, hpMotion⟩ := hTurn hφ hP hx false
    have hIn := hφ.comp hψIn
    have hsIn := hSignal hIn
    have hxIn := hx.subseq hψIn.tendsto_atTop
    have hpState := hxIn.pass hp hw hW hδ ha hsIn hA hTop hm
    have hKick := hpState.kick B z hz₀ hsIn.1 (hsIn.2.mono_right nhdsWithin_le_nhds)
      (broad_share_rate (W := W) hδ ha hsIn)
    obtain ⟨ψOut, hψOut, q, j', A', hA', hTop', hm', hq, hqP, hqMotion⟩ :=
      hTurn hIn (hK hIn hpP hpState.entry hz₀) hKick true
    have hOut := hIn.comp hψOut
    have hsOut := hSignal hOut
    have hOutTop := hψOut.tendsto_atTop
    have hImpulse := (hxIn.subseq hOutTop).impulse (hp.subseq hOutTop) hq hz₀ hw hW hδ ha
      hsOut hA (hOutTop.eventually hTop) (hOutTop.eventually hm) hA' hTop' hm'
    obtain ⟨ψWait, hψWait, x', q', hx'P, hx'Entry, hWaitMotion, hWaitPrice, hWaitSmall, hWaitCoeff⟩ :=
      hWait hOut hqP hImpulse T
    have hNext := ((hImpulse.subseq hψWait.tendsto_atTop).flight T).increment
      hx'Entry hWaitPrice hWaitSmall
    obtain ⟨ψTail, y, u', v', hψTail, hyP, hy, hHistory, he, hSum⟩ :=
      ih (fun a ha => hz a (List.mem_cons_of_mem _ ha)) (hOut.comp hψWait) hx'P hNext
    let ψ := ψIn ∘ ψOut ∘ ψWait ∘ ψTail
    have hAfterOut := hψWait.comp hψTail
    have hAfterIn := hψOut.comp hAfterOut
    have hψ : StrictMono ψ := hψIn.comp hAfterIn
    have hsFinal := hSignal (hφ.comp hψ)
    refine ⟨ψ, y, u', v', hψ, hyP, hy, ?_, ?_, ?_⟩
    · let l := L ∘ φ ∘ ψ
      let b' := b ∘ φ ∘ ψ
      let p' := p ∘ ψOut ∘ ψWait ∘ ψTail
      let q'' := q ∘ ψWait ∘ ψTail
      let x'' := x' ∘ ψTail
      have hpEntry : BroadEntry c l b' p' := hpState.entry.subseq hAfterIn.tendsto_atTop
      have hkEntry : BroadEntry c l b' (broadKick B l b' z p') := hKick.entry.subseq hAfterIn.tendsto_atTop
      have hbFinal := hsFinal.2.mono_right nhdsWithin_le_nhds
      exact ⟨broadFrameLabel c l p', broadFrameLabel c l (broadKick B l b' z p'),
        broadFrameLabel c l q'', broadFrameLabel c l x'',
        (hpEntry.labels hsFinal.1 hbFinal W).1.centre, (hkEntry.labels hsFinal.1 hbFinal W).1.centre,
        hpEntry.kick_eq B z hsFinal.1, hpMotion.subseq hAfterIn (hsIn.1.eventually_ge_atTop 0),
        hqMotion.subseq hAfterOut (hsOut.1.eventually_ge_atTop 0),
        hWaitMotion.subseq hψTail ((hSignal (hOut.comp hψWait)).1.eventually_ge_atTop 0), hHistory⟩
    · rw [he]
      simp only [dated, duration, List.map_cons, List.sum_cons, freeFlight_add_time,
        freeFlight_add_amp, add_assoc]
    · exact broad_share_cons (v := v ∘ ψ) (q := q' ∘ ψTail) hsFinal.1
        (annular_add hx.linear hz₀) (hWaitCoeff.subseq hψTail.tendsto_atTop) hSum

end QG.Scalar.Dynamics.Radiation
