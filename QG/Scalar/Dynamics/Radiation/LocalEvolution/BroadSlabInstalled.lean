import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadSlabComparison
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourMotion

/-! A physical colour and its inverse on the same selected interval for every band-one input. -/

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

/-- Both signs of the installed colour can be replaced by one interval
evolution with arbitrary inverse-power accuracy, uniformly in occupation.
Only the raw weighted form on the physical band is required. -/
theorem broad_slab_installed (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
      (∀ j, NewtonPositionTransfer c j (near j) 1) →
    let stage := fun i => W.stage (r i)
    ∀ p : ℕ, ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool)
      {T : Bool → ℕ → Op completedHilbert} {B M : ℝ}
      {V : Unitary completedHilbert completedHilbert},
      FromRows c s visible first stage Y.K (Y.A t) near T B M V →
      0 < M → 4*M ≤ d → NewtonColourRawForm c s visible first stage (Y.K b) (Y.A t b) near d →
      ∀ {U : Unitary completedHilbert completedHilbert},
      Installed c s visible first stage (Y.K b) near (T b) (2*B) M U →
      ∃ (A : Set ℝ) (F : Interval c s visible first stage (Y.K b) near (T b) (2*B) A),
        MeasurableSet A ∧ newtonColourBand d 4 ⊆ A ∧ A ⊆ Icc (d/4) (4*d) ∧
        ∀ v : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 1) v = v →
          let τ := -1 / c.hbar
          ‖U v - F.flow τ v‖ ≤ 4*(d^p)⁻¹*‖v‖ ∧
          ‖U.symm v - F.flow (-τ) v‖ ≤ 4*(d^p)⁻¹*‖v‖ := by
  filter_upwards [broad_slab_comparison c C] with j₀ compare
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos width stage p
  filter_upwards [compare Z Y hδ ha hW s pos width p,broad_interval_energy c p,
    eventually_gt_atTop (0:ℝ)] with d cmp energy hd t b T B M V install hM hSize raw U colour
  have rows : NewtonColourRows c s visible first stage (Y.K b) near (T b) d := by
    intro σ hσ w n v hv hE
    rw [newton_colour_read install pos b hv]
    exact raw σ hσ n v hv hE
  refine broad_slab_restore colour hM hSize (by positivity) (cmp t b install rows) ?_
  intro A D hA hSub τ hτ v hv
  exact energy D (rows.form hd D hA hSub) hτ hv

end QG.Scalar.Dynamics.Radiation
