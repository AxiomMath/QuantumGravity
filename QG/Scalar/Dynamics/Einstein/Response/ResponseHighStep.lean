import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseIncrement
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighCoefficient
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighAnnular

/-! Normalize the high radial increment in the same coordinates as the two signed turns.
The annular case accepts Theorem 4's pulse comparison. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem ResponseHighWait.share {c : Constants} {Z Y : Realized c}
    {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ} {x v : ℕ → Amp} {u : Amp}
    {f : Factors Y} {S : Sectors Y.H} {P : (ℕ → Amp) → Prop} {T : ℝ}
    {e : Canonical.Background Z}
    (h : ResponseHighWait e W δ a f S L b P x u T)
    (hw : Scheduled W j₀ w) (hc : ResponsePulseLimit e C w)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b)
    (hx : ResponseShareJet c W δ a L b x u v) :
    ResponseShareWait C w W δ a f S L b P x u T := by
  obtain ⟨y,hP,hI,hU,hPrice,he⟩ := h
  have hy := broad_high_entry (W := W) (δ := δ) (a := a) hs hδ ha hx.entry hI hPrice
  obtain ⟨hq,ho⟩ := response_increment_price (W := W) (δ := δ) (a := a) hs hPrice
  exact ⟨y,_,hP,hy,hU,hq,ho,response_high_coefficient e hw hc hs.1 T hx.linear
    (fun n => (QG.Scalar.Laboratory.newton_energy_label c 0 (hq.valid n) (hq.weighted n 1)).1) he⟩

end QG.Scalar.Fields
