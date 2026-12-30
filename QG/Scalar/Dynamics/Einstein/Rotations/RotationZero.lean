import QG.Scalar.Dynamics.Einstein.Rotations.RotationSmall
import QG.Scalar.Dynamics.Einstein.Rotations.RotationUndo
import QG.Scalar.Dynamics.Einstein.Rotations.RotationScale

/-! `sp:II:dy:fit-theorem`. Reopening the regular comparison on vanishing weighted entries.
The forward pass starts after the shear. The inverse pass ends before undoing it. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable (f : Factors (base c)) (B : Shear c)
    (hReg : f.regular = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hs : SmallSignal L b) (hl : ∀ n, 0 < L n)

include hReg hF hPay hδ hW hSpace hFirst hs

/-- Forward change at a kick. Keep the actual two-colour path to
supply the low-frequency entrance to the clock. -/
theorem rotation_zero_forward
    (hy : BroadEntry c L b (fun n => toAmp c (y n)))
    (hForward : RotationForward Q L (fun n => scaleKickCentre B (L n) (toAmp c (y n))) true) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (p : ℕ → Amp) (j : ℕ → ℕ) (R : ℕ → Tangent),
      BroadProfilePass C Z.window δ S.blocks.a j true (L ∘ φ)
        (fun n => scaleKickCentre B (L (φ n)) (toAmp c (y (φ n)))) p ∧
      BroadEntry c (L ∘ φ) (b ∘ φ) p ∧
      RotationLimit R ∧ RegularCut f B completedSectors (fun n => hl (φ n))
        (y ∘ φ) (fun n => toEnergy c (p n)) R := by
  have hx := response_shear_entry B hs.1 (hs.2.mono_right nhdsWithin_le_nhds) hy
  obtain ⟨φ,hφ,p,j,pass,hp,cut⟩ := rotation_small Q hF hPay hδ hW hSpace hFirst hs hx hForward
  rw [← hReg] at cut
  obtain ⟨R,hR,hCut⟩ := cut.forward f B (fun n => hl (φ n))
    (y := y ∘ φ) (fun n => hy.input.valid (φ n)) hp.input.valid
  exact ⟨φ,hφ,p,j,R,pass,hp,hR,hCut⟩

/-- Inverse change at an exit. The output after undoing the shear is
again a weighted entry at the original strength. -/
theorem rotation_zero_backward {p : ℕ → Amp} (hp : BroadEntry c L b p)
    (hForward : RotationForward Q L p false) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x : ℕ → Amp) (j : ℕ → ℕ) (V : ℕ → Tangent),
      let u := fun n => responseUndo B (L (φ n)) (x n)
      BroadProfilePass C Z.window δ S.blocks.a j false (L ∘ φ) (p ∘ φ) x ∧
      BroadEntry c (L ∘ φ) (b ∘ φ) u ∧
      RotationLimit V ∧ RegularCut f B completedSectors (fun n => hl (φ n))
        (fun n => toEnergy c (u n)) (fun n => toEnergy c (p (φ n))) V := by
  obtain ⟨φ,hφ,x,j,pass,hx,cut⟩ := rotation_small Q hF hPay hδ hW hSpace hFirst hs hp hForward
  have hL := hs.1.comp hφ.tendsto_atTop
  have hb := (hs.2.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have hu := (response_undo_entry B hL hb hx).1
  rw [← hReg] at cut
  obtain ⟨V,hV,hCut⟩ := cut.backward f B (fun n => hl (φ n)) hL
    (p := p ∘ φ) (fun n => hp.input.valid (φ n)) hx.input.valid
  exact ⟨φ,hφ,x,j,V,pass,hu,hV,hCut⟩

end QG.Scalar.Dynamics.Einstein
