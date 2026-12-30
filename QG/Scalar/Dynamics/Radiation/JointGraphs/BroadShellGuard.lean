import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGuardInput
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadAnnulusBand
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareTransfer
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadShellVisible

/-! Visibility and soft-leg control for a dated shell in either subtraction. -/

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

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The visibility and square margins absorb even a shell next to the
lower edge of the retained set. There is no upper radius cutoff. -/
theorem broad_shell_guard (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a), TrialOnsets W →
    let stage := fun i => W.stage (r i)
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ j, d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d →
      ∀ i, r j^(2/3:ℝ) ≤ r (Z.window.d+i) →
      ∀ {D : ℝ}, 0 ≤ D → ∀ {v}, BroadSoftBand c W l d v →
        let S := Z.window.datedShell completedSectors (Y.U D) i
        middle c visible stage j (S v) = S v ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
          ∀ a, c.hbar*‖k a‖ ≤ l^(-(53/100):ℝ) := by
  filter_upwards [broad_shell_visible c C] with j₀ shell
  intro W η Z visible Ec δ a Y hW stage
  let w := Z.window
  filter_upwards [broad_meeting_late c (broad_visible_middle c visible stage)
      (eventually_ge_atTop (2*w.C₁*1000)),broad_guard_scales c hW w.C₂,
      broad_body_band c,broad_annulus_band c] with l late scales body ann
  intro d hd hd' j hLo hHi i hi D hD v hv S
  obtain ⟨hWidth,tests⟩ := late hd
  obtain ⟨hCut,hLeg,hBody⟩ := body hd hd' hLo hHi
  obtain ⟨hSq,hCost⟩ := scales hd hd' hLo hHi
  have hd₀ : 0 ≤ d := by linarith only [hWidth,w.energy,c.quantum]
  obtain ⟨hAnn,hSep⟩ := ann hd hd' hLo hHi hi (w.stage i).1 (w.stage i).2
  have hE := broad_shell_energy w (Y.U D) i (v := v) hWidth
    (fun m => (hv m).mono fun _ hk hne => (hk hne).1)
  have hS := broad_shell_square w (Y.U D) i (v := v) (hCost _ hi)
    (fun m => (hv m).mono fun _ hk hne => (hk hne).2.2.2)
  have hV := shell Z.scheduled Z.start Y.windows hD i hd₀ hCut hAnn hSep (v := v)
    (fun m => (hv m).mono fun _ hk hne =>
      ⟨(hk hne).1,(hk hne).2.1,(hk hne).2.2.1⟩) hE
  refine ⟨(tests j hLo ?_).2.1,fun m => (hV m).mono fun _ hk hne => (hk hne).1⟩
  intro m
  filter_upwards [hE m,hV m,hS m] with k he hv hs hne
  obtain ⟨hEnergy,_,hPrice⟩ := hBody k (he hne)
  exact ⟨hEnergy,hPrice (hv hne).2,fun q => hLeg _ ((hv hne).1 q),hSq.trans (hs hne)⟩

end QG.Scalar.Dynamics.Radiation
