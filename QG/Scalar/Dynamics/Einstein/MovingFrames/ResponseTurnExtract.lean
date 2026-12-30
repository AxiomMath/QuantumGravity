import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTurnScale
import QG.Scalar.Dynamics.Radiation.Shares.BroadTurnExtract

/-! The Theorem 4 frequency split on reached weighted entries. Keep the original signal
bound on every actual entry when invoking the pair comparison at the auxiliary scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

open Recognition Witness
open QG.Scalar.Integration.RegisteredNearby (PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (outerWord)

variable {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)

set_option maxHeartbeats 2800000

/-- The large-frequency comparison is needed only at the actual
entry. Its frequency, energy, dyad and installed rows are unchanged
when the entry is viewed at a looser scale. -/
theorem response_turn_extract {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first)) (hs : SmallSignal L b)
    (hSub : ∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ))
    (hReach : BroadReachPass C Z.window δ S.blocks.a L b P)
    (hPair : BroadActivePairs Q L (responseTurnScale b)
      (fun φ p => P φ p ∧ BroadEntry c (L ∘ φ) (b ∘ φ) p)) :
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
  intro U X f T hMap φ x hφ hP hx sign
  let R := fun χ p => P χ p ∧ BroadEntry c (L ∘ χ) (b ∘ χ) p
  have hPass : BroadReachPass C Z.window δ S.blocks.a L (responseTurnScale b) R := by
    intro χ p j z q hχ hp _ hRadius h
    exact ⟨hReach hχ hp.1 hp.2 hRadius h,h.entry Z.scheduled (hs.1.comp hχ.tendsto_atTop) hp.2⟩
  have hs' : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  obtain ⟨_,he⟩ := response_turn_expansion S.design.windows δ S.blocks.a hs' hx
  obtain ⟨ψ,hψ,y,j,K,hK,hTop,hBand,pass,hy,move⟩ :=
    broad_turn_extract Q hF hPay hδ hW hSpace hFirst (response_turn_signal hs)
      (fun hχ hp hψ => ⟨hSub hχ hp.1 hψ,hp.2.subseq hψ.tendsto_atTop⟩)
      hPass hPair hMap hφ ⟨hP,hx⟩ he sign
  exact ⟨ψ,hψ,y,j,K,hK,hTop,hBand,pass,hy.1,move⟩

end QG.Scalar.Dynamics.Einstein
