import QG.Scalar.Dynamics.Einstein.Transport.OrbitRotation
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitBoundedShear
import QG.Scalar.Dynamics.Einstein.Rotations.RotationUndo

/-! The two regular changes in `sp:II:dy:fit-theorem`. Each pass retains its dyad, both
paths and the full signed comparison with the two physical factors. The inverse subtracts
the actual shear after the reverse pass. -/

noncomputable section

open Filter Set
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
    {j : ℕ → ℕ} {sign : Bool} {L : ℕ → ℝ} {x y : ℕ → Amp}

variable (f : Factors (base c)) (B : Shear c)
    (hReg : f.regular = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)

include hReg hF hPay hδ hW hSpace hFirst hL

theorem orbit_regular_forward (hy : BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n)))
    (hForward : OrbitForward Q L (fun n => scaleKickCentre B (L n) (toAmp c (y n))) true) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (q : ℕ → Amp) (j : ℕ → ℕ) (R : ℕ → Tangent),
      OrbitPass C Z.window δ S.blocks.a j true (L ∘ φ)
        (fun n => scaleKickCentre B (L (φ n)) (toAmp c (y (φ n)))) q ∧
      BroadEntry c (L ∘ φ) (fun _ => 1) q ∧
      OrbitFit c (L ∘ φ) (fun n => toEnergy c (q n))
        (fun n => toEnergy c (scaleKickCentre B (L (φ n)) (toAmp c (y (φ n))))) ∧
      RotationLimit R ∧ RegularCut f B completedSectors (fun n => hl (φ n))
        (y ∘ φ) (fun n => toEnergy c (q n)) R := by
  have hx := orbit_bounded_shear B hL hl hy
  obtain ⟨φ,hφ,q,j,pass,cut⟩ := orbit_rotation Q hF hPay hδ hW hSpace hFirst hL hx hForward
  have hL' := hL.comp hφ.tendsto_atTop
  have hx' := hx.subseq hφ.tendsto_atTop
  have hq := pass.entry Z.scheduled hL' hx'
  rw [← hReg] at cut
  obtain ⟨R,hR,hCut⟩ := cut.forward f B (fun n => hl (φ n))
    (y := y ∘ φ) (fun n => hy.input.valid (φ n)) hq.input.valid
  exact ⟨φ,hφ,q,j,R,pass,hq,pass.fit Z.scheduled hL' hx',hR,hCut⟩

theorem orbit_regular_backward {p : ℕ → Amp} (hp : BroadEntry c L (fun _ => 1) p)
    (hForward : OrbitForward Q L p false) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (x : ℕ → Amp) (j : ℕ → ℕ) (V : ℕ → Tangent),
      let u := fun n => responseUndo B (L (φ n)) (x n)
      OrbitPass C Z.window δ S.blocks.a j false (L ∘ φ) (p ∘ φ) x ∧
      BroadEntry c (L ∘ φ) (fun _ => 1) u ∧
      OrbitFit c (L ∘ φ) (fun n => toEnergy c (x n)) (fun n => toEnergy c (p (φ n))) ∧
      RotationLimit V ∧ RegularCut f B completedSectors (fun n => hl (φ n))
        (fun n => toEnergy c (u n)) (fun n => toEnergy c (p (φ n))) V := by
  obtain ⟨φ,hφ,x,j,pass,cut⟩ := orbit_rotation Q hF hPay hδ hW hSpace hFirst hL hp hForward
  have hL' := hL.comp hφ.tendsto_atTop
  have hp' := hp.subseq hφ.tendsto_atTop
  have hx := pass.entry Z.scheduled hL' hp'
  have hu := orbit_bounded_undo B hL' (fun n => hl (φ n)) hx
  rw [← hReg] at cut
  obtain ⟨V,hV,hCut⟩ := cut.backward f B (fun n => hl (φ n)) hL'
    (p := p ∘ φ) (fun n => hp.input.valid (φ n)) hx.input.valid
  exact ⟨φ,hφ,x,j,V,pass,hu,pass.fit Z.scheduled hL' hp',hV,hCut⟩

end QG.Scalar.Dynamics.Einstein
