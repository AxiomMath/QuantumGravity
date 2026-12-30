import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRowGuard
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellGuard
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawPrefix
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadPrune
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadMaskAgreement

/-! Cancellation above the common radius and the cost of the two omitted prefixes. -/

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

/-- The joint column has no leg strictly above the test threshold. -/
def broadPrune (l R : ℝ) : ℝ :=
  if R = 1 then 0 else l^(-97/100:ℝ)*R^(3/2:ℝ)

theorem broad_prune_nonneg {l R : ℝ} (hl : 0 ≤ l) (hR : 1 ≤ R) : 0 ≤ broadPrune l R := by
  unfold broadPrune
  split
  · exact le_rfl
  · positivity

/-- For local comparison the reference dyad can be zero. For global
comparison both masks are evaluated on the same grid-certified input. -/
theorem broad_raw_price (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ᶠ l : ℝ in atTop, ∀ {d R : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l → 1 ≤ R →
      ∀ (t b : Bool) (j k : ℕ), d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d →
        c.mass*r k ≤ 16*l → (t = true → d/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d) →
      ∀ {n : ℕ} {v : completedHilbert.E}, finiteCount (base c) n v →
        BroadSoftBand c W l d v → (t = true → BroadGrid c W Ec l d v) →
        BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) v →
        ‖Y.A t b n j v - Y.A t b n k v‖ ≤ 2*broadPrune l R*‖v‖ := by
  filter_upwards [broad_shell_guard c C] with j₀ shell
  intro W η Z visible Ec δ a Y hδ ha hW
  filter_upwards [broad_meeting_late c (eventually_ge_atTop 0)
    ((broad_raw_prefix Y).and (eventually_ge_atTop (0:ℝ))),broad_mask_agreement Y hδ ha,
    shell Z Y hW,broad_newton_pruned Y,broad_meeting_edge c]
    with l late mask fixed prune edge d R hd hd' hR t b j k hj hj' hk hkt n v hv band grid cap
  obtain ⟨cut, hd₀⟩ := (late hd).1
  have hD := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd₀
  have hJ := edge j (by linarith only [hd',hj'])
  have hK := edge k hk
  obtain ⟨I,J,hI,hJ',eq⟩ := cut t b j k n v hv band.energy _ hJ hK (by
    intro ht i hi
    obtain ⟨hLo,hHi⟩ := hkt ht
    have hRadius := hJ.trans hi.le
    have hb := band.restrict (broad_mask_support Y j i v)
    exact mask hd hd' hD j k i hj hj' hLo hHi hRadius (hK.trans hi.le)
      hv (grid ht) band.energy (fun m => (band m).mono fun _ h hne => (h hne).2.1)
      (fixed hd hd' j hj hj' i hRadius hD hb).2)
  rw [eq,two_mul (broadPrune l R),add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (prune hD hR j t I hI cap)
    (prune hD hR k t J hJ' cap))

end QG.Scalar.Dynamics.Radiation
