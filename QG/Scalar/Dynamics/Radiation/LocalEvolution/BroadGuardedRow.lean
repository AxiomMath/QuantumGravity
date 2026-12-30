import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellGuard
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRowGuard
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadVisibleGuard

/-! Comparison of both guarded corrections with the raw row minus the common visible row. -/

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

open QG.Scalar.Integration.RegisteredSubtraction (middle_visible subtractionWindow)
open private radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

theorem broad_middle_price (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      let stage := fun i => W.stage (r i)
      ∀ᶠ j in atTop, ∀ (t b : Bool) (n : ℕ) (v : completedHilbert.E),
        finiteCount (base c) n v →
          ‖middleRow c visible stage (Y.K b) (Y.A t b) j n v‖ ≤ (r j)^29*‖v‖ := by
  filter_upwards [broad_middle_operator_price c C,broad_middle_masked_operator_price c C]
    with j₀ raw masked
  intro W η Z visible Ec δ a Y hδ ha hW stage
  filter_upwards [subtractionWindow W hW.step,raw Z Y stage,masked Z Y stage hδ ha]
    with j window left right t b n v hv
  have sel := middle_visible c visible stage j (window c visible)
  cases t
  · exact (left sel b n v hv).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (radialDyad_one_le j) (by decide : 28 ≤ 29)) (norm_nonneg _))
  · exact right sel b n v hv

/-- On either placement, the common row is subtracted before taking
the position price. The total number cut does not enter this bound. -/
theorem broad_guarded_row (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
    let stage := fun i => W.stage (r i)
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ (t b : Bool) {ρ : ℝ} {n : ℕ} {z : completedHilbert.E}, finiteCount (base c) n z →
        BroadSoftBand c W l d z → (t = true → BroadGrid c W Ec l d z) →
        BroadPlaced Y s near t b l d ρ n z →
        ∀ j, d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d →
        ∀ e : Bool, let w := newtonHitPlacement c s j e d z
          let T := newtonColourVisible c visible stage (Y.K b) d n
          let R := newtonColourDifference c visible stage (Y.K b) (Y.A t b) near d n j
          ‖R w - (Y.A t b n j - T) w‖ ≤ 2*ρ := by
  filter_upwards [broad_shell_guard c C,broad_middle_price c C] with j₀ shell price
  intro W η Z visible Ec δ a Y hδ ha hW s first near hNear stage
  have hThreshold := broad_meeting_late c
    ((broad_guard_price c visible hW).and ((broad_visible_row_guard c visible hW).and
      (broad_common_scale.and ((price Z Y hδ ha hW).and (eventually_ge_atTop first)))))
    ((broad_row_guard Y).and (eventually_ge_atTop (0:ℝ)))
  filter_upwards [hThreshold,broad_soft_guards c hW visible,shell Z Y hW] with l late guard fixShell
  intro d hd hd' t b ρ n z hz hSoft hGrid hTest j hLo hHi e w T R
  obtain ⟨⟨row,hd₀⟩,dyad⟩ := late hd
  obtain ⟨guardPrice,common,hScale,bound,hj⟩ := dyad j hLo
  let M := middle c visible stage j
  have hPlace := newton_hit_residual_placements c s j n d e
  have hw : finiteCount (base c) n w :=
    (DFunLike.congr_fun hPlace.2.1.symm.eq z).trans (congrArg (newtonHitPlacement c s j e d) hz)
  have hBand := hSoft.restrict (broad_placement_support c s j e d z)
  obtain ⟨hM,hO⟩ := guard hd hd' j hLo hHi hSoft
  have hMw := (guard hd hd' j hLo hHi hBand).1
  obtain ⟨hInput,hOutput⟩ := hTest j hLo hHi hM hO hGrid e
  have hRow := row l j (fun i hi _ h => (fixShell hd hd' j hLo hHi i hi
    (mul_nonneg (by norm_num) hd₀) h).1) t b n
  have hRaw := (hRow w hw hBand).1
  have hT : M (T w) = T w := common hHi (Y.K b) n
    (fun k hk v hCount h => (hRow v hCount h).2 k (hScale k hk)) w hw hBand hMw
  have hMiddle : M ((Y.A t b n j - T) w) = (Y.A t b n j - T) w := by
    change M (Y.A t b n j w - T w) = _
    rw [map_sub,show M (Y.A t b n j w) = _ from hRaw,hT]
    rfl
  obtain ⟨hEq,hPrice⟩ := guardPrice d hHi (Y.K b) (Y.A t b) hNear hj n _
    (bound t b n) w hw hMw hMiddle
  rw [hEq] at hOutput
  rw [two_mul]
  exact hPrice.trans (add_le_add hInput hOutput)

end QG.Scalar.Dynamics.Radiation
