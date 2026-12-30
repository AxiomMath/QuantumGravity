import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareExtract
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareReturn

/-! A closed history and its fitted return along the same extracted subsequence. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition hiding duration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {L b : ℕ → ℝ}
    {B : Shear c}
    {X : Realized c} {f : Factors X} {S : Sectors X.H} {s : History}

theorem broad_share_return_extract {P : (ℕ → ℕ) → (ℕ → Amp) → Prop}
    {e : Canonical.Background (base c)}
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
    (hZero : P id 0) (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) B)
    (hclose : closing c s) {r₀ : Amp} (hr : Canonical.ReturnWave e s r₀) :
    ∃ (φ : ℕ → ℕ) (y v : ℕ → Amp), StrictMono φ ∧ P φ y ∧
      BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) y 0 v ∧
      BroadHistory f S B (L ∘ φ) (b ∘ φ) s 0 (broadFrameLabel c (L ∘ φ) y) ∧
      FittedReturn e s (b ∘ φ) (fun n => toEnergy c (y n)) := by
  obtain ⟨φ, y, z, v, hφ, hP, hy, hPath, he, hC⟩ :=
    broad_share_extract hw hW hδ ha hs hK hTurn hWait hclose.1
      (φ := id) strictMono_id hZero (BroadShareExpansion.zero c W δ a L b)
  have hInput : (0 : ℕ → Amp) ∘ φ = 0 := by
    funext n
    rfl
  rw [hInput] at hPath hC
  have hs' : SmallSignal (L ∘ φ) (b ∘ φ) := ⟨hs.1.comp hφ.tendsto_atTop, hs.2.comp hφ.tendsto_atTop⟩
  have hFit := hC.fitted hy he hs' hc hclose hr
  have hz := broad_free_linear_zero hclose hy.linear he
  rw [hz] at hy
  rw [broad_frame_zero] at hPath
  exact ⟨φ, y, v, hφ, hP, hy, hPath, hFit⟩

end QG.Scalar.Dynamics.Radiation
