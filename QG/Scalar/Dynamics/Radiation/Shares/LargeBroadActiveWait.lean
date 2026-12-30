import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHighIncrement
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadHighWaits

/-! The active radial wait at a single reached broad centre. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

/-- The active wait supplies the outgoing intervals, motion and priced
increment, together with its coefficient in the return-wave coordinates. -/
def BroadActiveWait {c : Constants} {X : Realized c}
    (e : Canonical.Background (base c)) (B : Shear c) (W : Windows) (δ a : ℝ)
    (f : Factors X) (S : Sectors X.H) (L b : ℕ → ℝ) (P : (ℕ → Amp) → Prop)
    (x : ℕ → Amp) (u : Amp) (T : ℝ) : Prop :=
  ∀ (z : Label) (hz : Annular (amplitude c.hbar z)), amplitude c.hbar z = u →
    ∀ p : Amp, Canonical.ReturnWave e (closingPulse c T z hz) p →
    ∃ y : ℕ → Amp, P y ∧ OpeningIntervals c L y ∧
      BroadMotion X S L (broadFrameLabel c L x) (broadFrameLabel c L y)
        (fun n => pulseRadialWait f (L n*T)) ∧
      MiddleInput (fun n => broadShareCost W δ a L b n * (b n)^2)
        (fun n => y n - freeFlight T (x n)) ∧
      BroadCoefficientError c (fun n =>
        toEnergy c (((b n)^2)⁻¹ • (y n - freeFlight T (x n)) -
          (1 - broadShare W δ a (L n) (b n)) •
            (p - (freeFlight T (broadFreeDrift B (L n) u) -
              broadFreeDrift B (L n) (freeFlight T u)))))

/-- Normalize the active increment and use the pulse limit to identify
the complementary coefficient of the reached wait. -/
theorem broad_active_wait {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {W : Windows} {δ a : ℝ} {X : Realized c}
    {f : Factors X} {S : Sectors X.H} {L b : ℕ → ℝ} {B : Shear c} {P : (ℕ → Amp) → Prop}
    {e : Canonical.Background (base c)} {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp}
    (hs : SmallSignal L b) (hδ : 0 < δ) (ha : 0 < a)
    (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hx : BroadShareExpansion c W δ a L b x u v) (T : ℝ)
    (h : BroadActiveWait e B W δ a f S L b P x u T) :
    BroadShareWait C w W δ a f S L b P x u T := by
  obtain ⟨z, hz, p, he, hp, hPulse⟩ := broad_share_annular_limit hc hs.1 T hx.linear
  obtain ⟨y, hyP, hIntervals, hMotion, hStep, hCoefficient⟩ := h z hz he p hp
  have hEntry := broad_high_entry (W := W) (δ := δ) (a := a)
    hs hδ ha hx.entry hIntervals hStep
  obtain ⟨q, hPrice, hSmall, hHigh⟩ :=
    broad_high_increment (c := c) (W := W) (δ := δ) (a := a) hs hStep hCoefficient
  exact ⟨y, q, hyP, hEntry, hMotion, hPrice, hSmall,
    broad_share_limit hs.1 (fun n => broad_share_unit W δ a (L n) (b n)) hx.linear hPulse hHigh⟩

end QG.Scalar.Dynamics.Radiation
