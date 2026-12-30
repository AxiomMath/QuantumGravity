import QG.Scalar.Dynamics.Radiation.ThinShells.BroadHitMenu
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTransport
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer

/-! A reached displacement on a leading comparison from the vacuum frame. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- One finite detector family per dyad, valid at all sufficiently large
scales of each reached sequence and for every incident fluctuation. -/
def BroadDetection (c : Constants) (W : Windows) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop :=
  ∃ G, BroadHitMenu c G ∧
    ∀ {L b : ℕ → ℝ} {x : ℕ → Amp},
      Tendsto L atTop atTop → Tendsto b atTop (𝓝 0) → BroadEntry c L b x →
      BroadFrequencyLarge W L x → P L x →
      ∀ {R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}, BroadInputs (base c) L R D v →
      ∀ p > (0:ℝ), ∀ᶠ n in atTop,
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
        ∀ j, L n^(99/100:ℝ)/8 ≤ c.mass*r j → c.mass*r j ≤ 8*L n →
          ∃ Q ∈ G j, ‖u-Q u‖ ≤ L n^(-p)*D n

local notation "Auto" => Unitary completedHilbert completedHilbert

/-- Record an entire unplaced path by a leading comparison and its
image of the vacuum. The comparison controls arbitrary inputs. -/
def BroadTrace (c : Constants) (H : (ℕ → ℝ) → (ℕ → completedHilbert.E) → Prop)
    (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  ∃ U : ℕ → Auto, BroadTransfer (base c) completedSectors L 0 (broadFrameLabel c L x) U ∧
    H L (fun n => U n completedSectors.vac)

variable {c : Constants} {L : ℕ → ℝ} {x y : ℕ → Amp}
    {H : (ℕ → ℝ) → (ℕ → completedHilbert.E) → Prop}

theorem BroadTrace.push (h : BroadTrace c H L x) (hL : Tendsto L atTop atTop)
    {U : ℕ → Auto}
    (hu : BroadTransfer (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L y) U)
    (step : ∀ {v}, H L v → H L (fun n => U n (v n))) :
    BroadTrace c H L y := by
  obtain ⟨V,hV,hM⟩ := h
  exact ⟨_,BroadTransfer.trans hL hV hu,step hM⟩

theorem BroadTrace.comp (h : BroadTrace c H L x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (step : ∀ {v}, H L v → H (L ∘ φ) (v ∘ φ)) :
    BroadTrace c H (L ∘ φ) (x ∘ φ) := by
  obtain ⟨U,⟨V,hV⟩,hM⟩ := h
  refine ⟨U ∘ φ,⟨V ∘ φ,hV.graph.comp hφ,?_⟩,step hM⟩
  intro ξ hξ
  obtain ⟨k,hk,test⟩ := hV.price ξ hξ
  exact ⟨k,hk,hφ.eventually test⟩

end QG.Scalar.Dynamics.Radiation
