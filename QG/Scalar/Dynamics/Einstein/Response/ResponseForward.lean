import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTurnExtract
import QG.Scalar.Dynamics.Radiation.Shares.BroadActiveForward

/-! Signed response turns from forward prices on reached entries. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation Recognition Witness
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {L b : ℕ → ℝ} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

/-- The forward prices on reached large-frequency entries suffice for
either signed turn. The auxiliary expansion preserves the original entry
bound in the reached predicate used for those prices. -/
theorem response_turn_forward {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first)) (hs : SmallSignal L b)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hReach : BroadReachPass C Z.window δ S.blocks.a L b P)
    (hForward : ∀ {φ x}, StrictMono φ → P φ x → BroadEntry c (L ∘ φ) (b ∘ φ) x →
      BroadFrequencyLarge S.design.windows (L ∘ φ) x →
      ∀ {j : ℕ → ℕ}, (∀ᶠ n in atTop, let d := L (φ n) * xNorm 0 (toEnergy c (x n))^2
        d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadForwardPrices Q (j ∘ ψ) (L ∘ φ ∘ ψ) (x ∘ ψ)) :
    let U := (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map
    ∀ {X : Realized c} {f : Factors X} {T : Sectors X.H},
    (∀ {l : ℕ → ℝ} {x y : ℕ → Amp} {sign : Bool},
      BroadMotion (base c) completedSectors l (broadFrameLabel c l x) (broadFrameLabel c l y)
        (fun _ => if sign then U else U.symm) →
      BroadMotion X T l (broadFrameLabel c l x) (broadFrameLabel c l y)
        (fun _ => if sign then f.regular else f.regular.symm)) →
    ∀ {φ x}, StrictMono φ → P φ x → BroadEntry c (L ∘ φ) (b ∘ φ) x → ∀ sign : Bool,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadShareTurn C Z.window δ S.blocks.a f T (L ∘ φ ∘ ψ)
        (P (φ ∘ ψ)) (x ∘ ψ) sign := by
  refine response_turn_extract Q hF hPay hδ hW hSpace hFirst hs hSub hReach ?_
  let R := fun φ p => P φ p ∧ BroadEntry c (L ∘ φ) (b ∘ φ) p
  have hPass : BroadReachPass C Z.window δ S.blocks.a L (responseTurnScale b) R := by
    intro φ p j sign q hφ hp _ hRadius h
    exact ⟨hReach hφ hp.1 hp.2 hRadius h, h.entry Z.scheduled (hs.1.comp hφ.tendsto_atTop) hp.2⟩
  apply broad_active_of_forward Q hδ hW (response_turn_signal hs) hPass
  intro φ x u v hφ hp _ hLarge j hMeet
  exact hForward hφ hp.1 hp.2 hLarge (j := j) hMeet

end QG.Scalar.Dynamics.Einstein
