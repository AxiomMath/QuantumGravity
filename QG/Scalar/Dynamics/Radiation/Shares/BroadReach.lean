import QG.Scalar.Dynamics.Radiation.Shares.BroadTurnExtract
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseUndo

/-! Common reached label predicate for the response and the closing lists. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open Einstein

/-- The compact test is made at every incident dyad, with the same
menus available before the two position cutoffs are selected. -/
def BroadOnMenu (c : Constants) (A : ℕ → Set RealFrameAmbient) (L : ℕ → ℝ)
    (x : ℕ → Amp) : Prop :=
  ∀ᶠ n in atTop, ∀ j : ℕ, L n^(99/100:ℝ)/8 ≤ c.mass*r j →
    c.mass*r j ≤ 8*L n → ampLp (x n) ∈ A j

theorem BroadOnMenu.comp {c : Constants} {A : ℕ → Set RealFrameAmbient} {L : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadOnMenu c A L x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BroadOnMenu c A (L ∘ φ) (x ∘ φ) := hφ.eventually h

/-- The order-two weighted laboratory representative at the physical scale. -/
def broadLabRead (l : ℝ) (x : Amp) : RealFrameAmbient :=
  ampLp (weightAmp (labelWeight 2) (dilate l (l • x)))

/-- Reached labels for the two signed applications. The position menus are
chosen before the lists, the extraction and the observation. -/
structure BroadReach {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (δ a : ℝ) (A : ℕ → Set RealFrameAmbient)
    (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  zero : ∀ {L}, Tendsto L atTop atTop → P L 0
  comp : ∀ {L x φ}, P L x → Tendsto φ atTop atTop → P (L ∘ φ) (x ∘ φ)
  menu : ∀ {L b x}, P L x → BroadEntry c L b x → Tendsto L atTop atTop → BroadOnMenu c A L x
  impulses : ∀ {L b x}, SmallSignal L b → P L x → BroadEntry c L b x →
    P L (fun n => responseUndo (lateShear c) (L n) (x n)) ∧
    ∀ z : Label, P L (fun n => scaleKickCentre (lateShear c) (L n) (x n + b n • amplitude c.hbar z)) ∧
      P L (broadKick (lateShear c) L b z x)
  flight : ∀ {L b x}, Tendsto L atTop atTop → P L x → BroadEntry c L b x → ∀ T : ℝ,
    P L (fun n => freeFlight T (x n))
  arc : ∀ {j : ℕ → ℕ} {i : Bool} {L x f}, P L x → OpeningArc C w δ a j i L x f →
    (∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n) →
    ∀ {t : ℕ → ℝ}, (∀ n, t n ∈ Icc (-1:ℝ) 1) → P L (fun n => f n (t n))

variable {c : Constants} {N : ℕ} {δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {L b : ℕ → ℝ} {x : ℕ → Amp}
    {A : ℕ → Set RealFrameAmbient} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}

theorem BroadReach.pass (h : BroadReach C w δ a A P) (L b : ℕ → ℝ) :
    BroadReachPass C w δ a L b (fun φ => P (L ∘ φ)) := by
  rintro φ x j sign y _ hx _ hm ⟨f,g,hf,hg,rfl⟩
  have hT (_ : ℕ) : (if sign then (1:ℝ) else -1) ∈ Icc (-1:ℝ) 1 := by cases sign <;> norm_num
  have hj := hm.mono fun _ hn => hn.2
  exact h.arc (h.arc hx hf hj hT) hg hj hT

/-- A further family of images may be included before fixing positions,
for the complementary radial evolution. -/
def BroadLabImage (F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient)
    (L : ℕ → ℝ) (x y : ℕ → Amp) : Prop :=
  ∀ᶠ n in atTop, ∀ H : Set RealFrameAmbient, broadLabRead (L n) (x n) ∈ H →
    broadLabRead (L n) (y n) ∈ F ⌈L n⌉₊ H

end QG.Scalar.Dynamics.Radiation
