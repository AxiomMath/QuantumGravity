import QG.Scalar.Dynamics.Radiation.SoftModes.PowerPlacement
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCompare
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphWord

/-! Both orientations of the placements around one kick. The comparison
uses the inverse inner rotation followed by the forward inner rotation. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields
open private innerPulseComoving innerPulseComoving_apply
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L b : ℕ → ℝ}
    {f : Factors x} {M : ℕ → ℝ} {Q Z : Unitary x.H x.H} {W : Canonical.RadialDelay.Windows}

private theorem powerTransfer_eq {a g : ℕ → Amp} {U V U' V' : ℕ → Unitary x.H x.H}
    (h : PowerTransfer x S L b a g U V)
    (hU : ∀ n v, U n v = U' n v) (hV : ∀ n v, V n v = V' n v) :
    PowerTransfer x S L b a g U' V' := by
  have h₁ : U = U' := by funext n; ext v; exact hU n v
  have h₂ : V = V' := by funext n; ext v; exact hV n v
  rwa [← h₁,← h₂]

set_option maxHeartbeats 1200000 in
theorem powerTransfer_kick (hF : x.F = S.fock c.hbar)
    (hBounds : Canonical.FactorBounds f)
    (hPrefix : PowerPlacementFix x W (pulsePrefix f))
    (hReg : f.regular = Z.trans Q)
    (hQ : GraphControl x.F.energy Q ∧ GraphControl x.F.energy Q.symm)
    (hOuter : PowerPlacementFix x W Q) (hL : Tendsto L atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) {a d g h : ℕ → Amp}
    (ha : ∀ᶠ n in atTop, ∃ y, MovingPowerCentre c (L n) M δ y ∧ a n = L n • toAmp c y)
    (hd : ∀ᶠ n in atTop, ∃ y, MovingPowerCentre c (L n) M δ y ∧ d n = L n • toAmp c y)
    (hg : ∀ᶠ n in atTop, ∃ y, MovingPowerCentre c (L n) M δ y ∧ g n = L n • toAmp c y)
    (hh : ∀ᶠ n in atTop, ∃ y, MovingPowerCentre c (L n) M δ y ∧ h n = L n • toAmp c y)
    {U : ℕ → Unitary x.H x.H}
    (hIn : PowerTransfer x S L b a d (fun _ => Z.symm)
      (fun n => innerPulseComoving x (L n) Z.symm))
    (hStep : PowerTransfer x S L b d g U (fun _ => LinearIsometryEquiv.refl ℂ x.H.E))
    (hOut : PowerTransfer x S L b g h (fun _ => Z)
      (fun n => innerPulseComoving x (L n) Z)) :
    PowerTransfer x S L b a h (fun n => pulsePlaced f (U n))
      (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
  obtain ⟨hp,hp'⟩ := pulsePrefix_graph hBounds
  have h₀ := hOuter.symm.transfer S hF hQ.2 hL (b := b) hδ ha
  have h₁ := hPrefix.symm.transfer S hF hp' hL (b := b) hδ hd
  have h₂ := hPrefix.transfer S hF hp hL (b := b) hδ hg
  have h₃ := hOuter.transfer S hF hQ.1 hL (b := b) hδ hh
  have hLeft := (h₀.trans hL hIn).trans hL h₁
  have hRight := (h₂.trans hL hOut).trans hL h₃
  apply powerTransfer_eq ((hLeft.trans hL hStep).trans hL hRight)
  · intro n v
    simp only [pulsePlaced,hReg,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans]
  · intro n v
    change (x.F.scaling (L n)).symm
      (Z (x.F.scaling (L n) ((x.F.scaling (L n)).symm
        (Z.symm (x.F.scaling (L n) v))))) = v
    simp only [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]

end QG.Scalar.Dynamics.Radiation