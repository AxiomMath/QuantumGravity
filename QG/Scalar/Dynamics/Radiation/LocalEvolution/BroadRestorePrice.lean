import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRawPrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGuardedRow
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRestoration
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRawStone
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInnerZero

/-! Finite-column restoration on the central band with a common target for every placement. -/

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

open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

/-- The local reference row at radius one is the generator of the
actual inner group at every finite occupation. -/
theorem broad_local_reference (Y : NewtonRows Z visible Ec δ a)
    {F : Bool → NewtonLocalGroup c} (rot : NewtonLocalRotation Z F)
    (b : Bool) {n : ℕ} {v : completedHilbert.E} (hv : finiteCount (base c) n v) :
    Y.A false b n 0 v = (F b).row n v := by
  obtain ⟨_,_,_,_,row,_⟩ := broad_raw_stone Y false b 0
  refine graphUnique (broad_inner_zero Y rot b v _ ?_) ((F b).step n v hv).1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact graphUnique (row n v hv) (row m v (finiteCount_mono hm hv))

theorem broad_band_widen {d p q : ℝ} (hd : 0 < d) (hp : p ≤ q) {v : completedHilbert.E}
    (hv : (base c).F.energy.P (newtonColourBand d p) v = v) :
    (base c).F.energy.P (newtonColourBand d q) v = v := by
  exact (congrArg ((base c).F.energy.P (newtonColourBand d q)) hv.symm).trans
    ((outer_projection_of_subset (base c).F.energy measurableSet_Icc measurableSet_Icc
      (newton_colour_mono hd hp) v).trans hv)

/-- The polarized partition adds at most seven errors. Only the
omitted prefixes and the two position errors enter the estimate. -/
theorem broad_restore_projected (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
    ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
    let stage := fun i => W.stage (r i)
    ∀ᶠ l : ℝ in atTop, ∀ {d R : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l → 1 ≤ R →
      ∀ (t b : Bool) (k : ℕ), c.mass*r k ≤ 16*l →
        (t = true → d/8 ≤ c.mass*r k ∧ c.mass*r k ≤ 8*d) →
      ∀ {ρ : ℝ} {n : ℕ} {z : completedHilbert.E}, 0 ≤ ρ → finiteCount (base c) n z →
        BroadSoftBand c W l d z → (t = true → BroadGrid c W Ec l d z) →
        BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) z →
        BroadPlaced Y s near t b l d ρ n z →
        let P := (base c).F.energy.P (newtonColourBand d 10)
        let u := newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n z
        ‖P (u - Y.A t b n k z)‖ ≤ 7*(2*ρ + 2*broadPrune l R*‖z‖) := by
  filter_upwards [broad_raw_price c C,broad_guarded_row c C] with j₀ price guard
  intro W η Z visible Ec δ a Y hδ ha hW s first near pos stage
  filter_upwards [price Z Y hδ ha hW,guard Z Y hδ ha hW s pos,eventually_ge_atTop (0:ℝ),
    broad_meeting_late c (eventually_ge_atTop 0)
      ((newton_colour_restore c s first).and (eventually_gt_atTop (0:ℝ)))]
    with l row test hl late d R hd hd' hR t b k hk hkt ρ n z hρ hz band grid cap placed P u
  obtain ⟨restore,hd₀⟩ := (late hd).1
  have hPrune := broad_prune_nonneg hl hR
  refine restore (K := Y.K b) (H := Y.A t b) (near := near) (F := Y.A t b n k)
    (visible := visible) (stage := stage) (v := z) (n := n) (by positivity)
    (broad_band_widen hd₀ (by norm_num) band.energy) ?_
  unfold NewtonColourCorrection
  intro E P' T G j hj A _ x hx
  obtain ⟨e,rfl⟩ : ∃ e, x = newtonHitPlacement c s j e d z := by
    rcases hx with rfl | rfl
    · exact ⟨false,band.energy.symm⟩
    · exact ⟨true,congrArg A band.energy.symm⟩
  let w := newtonHitPlacement c s j e d z
  have hPlace := newton_hit_residual_placements c s j n d e
  have hw : finiteCount (base c) n w :=
    (DFunLike.congr_fun hPlace.2.1.symm.eq z).trans (congrArg (newtonHitPlacement c s j e d) hz)
  have hwNorm : ‖w‖ ≤ ‖z‖ :=
    ((newtonHitPlacement c s j e d).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) hPlace.1)
  have supp := broad_placement_support c s j e d z
  have hRow := row hd hd' hR t b j k hj.1 hj.2 hk hkt hw (band.restrict supp)
    (fun ht => (grid ht).restrict supp) (broad_support_cap c supp cap)
  have hG := test hd hd' t b hz band grid placed j hj.1 hj.2 e
  have hMeas : MeasurableSet (newtonColourBand d 10) := measurableSet_Icc
  refine ((fromSpectral E).toEvents.contract hMeas _).trans ?_
  have eq : G j w - (Y.A t b n k - T) w =
      (G j w - (Y.A t b n j - T) w) + (Y.A t b n j w - Y.A t b n k w) := by
    simp only [sub_apply]
    abel
  change ‖G j w - (Y.A t b n k - T) w‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add hG
    (hRow.trans (mul_le_mul_of_nonneg_left hwNorm (by positivity))))

end QG.Scalar.Dynamics.Radiation
