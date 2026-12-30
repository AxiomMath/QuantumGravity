import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuumPlacement
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangent

/-! The placed impulse has an exact moving tangent and preserves joint columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L : ℕ → ℝ}

/-- Compose the exact impulse and the two square-cap placements with the
regular transfers in their physical frames. -/
theorem broadVacuumTransfer_kick (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → pulsePrefix f v = v)
    (z : Label) (hz : Annular (amplitude c.hbar z)) {b : ℕ → ℝ} (hs : SmallSignal L b)
    {a d g h : ℕ → Amp} (hd : BroadCentre c L d) (hg : BroadCentre c L g)
    (hImpulse : ∀ᶠ n in atTop, g n = idealImpulseExit A (L n) (d n)
      (dilate (L n) ((L n*b n) • amplitude c.hbar z)))
    (hK : ∃ K : ℝ, ∀ {l : ℝ} (hl : 0 < l) (u v : realFrameSpace),
      |(responseLargeKickQuadratic A hl (amplitude c.hbar z)).B u v| ≤ K*‖u‖*‖v‖)
    (hIn : BroadVacuumTransfer x S L a d (fun _ => f.regular.symm))
    (hOut : BroadVacuumTransfer x S L g h (fun _ => f.regular)) :
    BroadVacuumTransfer x S L a h (fun n =>
      pulsePlaced f (A.W S B (dilate (L n) ((L n*b n) • amplitude c.hbar z)))) := by
  have hDValid : ∀ᶠ n in atTop, Amplitude (d n) := by
    obtain ⟨M, _, hCentre⟩ := hd
    filter_upwards [hCentre 1 one_pos] with n ⟨y, _, _, hAmp, _, he⟩
    rw [he]
    exact line_valid hAmp (L n)
  have hFixInv (v : x.H.E) (hv : QG.Scalar.Integration.SquareCap x r v) : (pulsePrefix f).symm v = v :=
    (pulsePrefix f).symm_apply_eq.mpr (hFix v hv).symm
  obtain ⟨hPrefix, hPrefixInv⟩ := pulsePrefix_graph hBounds
  have hBefore := BroadVacuumTransfer.square S hF hPrefixInv hr hFixInv hs.1 hd
  have hAfter := BroadVacuumTransfer.square S hF hPrefix hr hFix hs.1 hg
  let U (n : ℕ) := A.W S B (dilate (L n) ((L n*b n) • amplitude c.hbar z))
  obtain ⟨hForward, hBackward⟩ := broadImpulse_joint A S B hF z hz hs hDValid hImpulse
  have hTangent := broadImpulse_tangent A S B hF hz hs hDValid hImpulse hK
  have hStep : BroadVacuumTransfer x S L d g U :=
    BroadVacuum.exact_of_tangent hs.1 hTangent hForward hBackward
  have hLeft := BroadVacuumTransfer.trans hs.1 hIn hBefore
  have hRight := BroadVacuumTransfer.trans hs.1 hAfter hOut
  have hFull := BroadVacuumTransfer.trans hs.1 (BroadVacuumTransfer.trans hs.1 hLeft hStep) hRight
  refine hFull.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) ?_
  exact Eventually.of_forall fun n v => by
    simp only [pulsePlaced, U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans]

end QG.Scalar.Dynamics.Radiation
