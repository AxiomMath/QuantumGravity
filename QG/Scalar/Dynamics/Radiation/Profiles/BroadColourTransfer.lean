import QG.Scalar.Dynamics.Radiation.ThinShells.BroadWindowClip
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadRestorePrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadCorrectionTransfer

/-! Energy transfer of the literal common plus polarized series at every finite occupation. -/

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

open QG.Scalar.Integration.RegisteredConversionWindow (narrow wide narrow_borel wide_borel)
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

/-- Both polarized orientations cost one row width and two position
widths. The exterior multipliers allow the two positions to be clipped. -/
theorem broad_series_transfer (Y : NewtonRows Z visible Ec δ a) (s : Schedule)
    {first : ℕ} {near : ℕ → Op completedHilbert} (pos : Position c first near)
    (transfer : ∀ j, NewtonPositionTransfer c j (near j) 1) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (stage : ℕ → ℕ) (n : ℕ),
      let T := newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n
      ∀ p ∈ Icc (0:ℝ) 10, ∀ v, finiteCount (base c) n v →
        E.P (newtonColourBand d p) v = v → E.P (newtonColourBand d (p+3/16)) (T v) = T v := by
  intro E
  filter_upwards [broad_row_transfer Y,broad_correction_transfer Y,
    newton_colour_partition c s first,eventually_gt_atTop (0:ℝ)] with d row correction part hd
  intro t b stage n T p hp v hv band
  let A := newtonColourBand d p
  let B := newtonColourBand d (p+3/16)
  let P := E.P (newtonColourBand d 10)
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hPv : P v = v := broad_band_widen hd hp.2 band
  have hCeil : newtonColourBand d 10 ⊆ Iic (2*d) :=
    fun _ he => he.2.trans (by linarith only [hd])
  have hBound : boundedEnergy (base c) (2*d) v :=
    (congrArg (E.P (Iic (2*d))) hPv.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Iic hCeil v).trans hPv)
  obtain ⟨I,_,mem,hFirst,_,off,_⟩ := part
  let f (j : ℕ) := fun e => narrow c s j e * narrow c s j e
  let g (j : ℕ) := wide c j
  let R := newtonColourDifference c visible stage (Y.K b) (Y.A t b) near d n
  let U := newtonColourVisible c visible stage (Y.K b) d n
  have hOff (j : ℕ) (hj : j ∉ I) : E.bounded (f j) v = 0 ∧ E.bounded (g j) v = 0 := by
    have h : E.bounded (f j) (P v) = 0 ∧ E.bounded (g j) (P v) = 0 := off j hj v
    rwa [hPv] at h
  have hU : E.P B (U v) = U v := broad_band_widen hd (by linarith : p+1/16 ≤ p+3/16)
    ((row p hp.1 t b stage n v hv band).2 d)
  have hPart (j : ℕ) (hj : j ∈ I) :
      let N := E.bounded (f j)
      let W := E.bounded (g j)
      E.P B (N (R j (W v))) = N (R j (W v)) ∧
        E.P B (W (R j (N v))) = W (R j (N v)) := by
    intro N W
    let Q := E.P (Icc 0 (64*(c.mass*r j)))
    have hQ : Q v = v := by
      have hSub : newtonColourBand d 10 ⊆ Icc 0 (64*(c.mass*r j)) :=
        Icc_subset_Icc (by linarith only [hd]) (by linarith only [hd,((mem j).mp hj).1])
      exact (congrArg Q hPv.symm).trans
        ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub v).trans hPv)
    have step {a b' : ℝ → ℂ} (ha : IsBoundedBorel a) (hb : IsBoundedBorel b')
        (clip : ∀ x, E.bounded a (Q x) = E.bounded a x) :
        E.P B (E.bounded a (R j (E.bounded b' v))) = E.bounded a (R j (E.bounded b' v)) := by
      let w := E.bounded b' v
      have hCount := outer_energy_multiplier_finiteCount (x := base c) hb hv
      have hBand : E.P A w = w :=
        (wickVertexDyadic_event_multiplier E hA hb v).trans (congrArg (E.bounded b') band)
      have hQw : Q w = w :=
        (wickVertexDyadic_event_multiplier E measurableSet_Icc hb v).trans
          (congrArg (E.bounded b') hQ)
      have hFix : E.P B (Q (R j w)) = Q (R j w) :=
        correction p hp.1 t b stage pos (hFirst j hj) le_rfl (transfer j) n w hCount hBand hQw
      change E.P B (E.bounded a (R j w)) = E.bounded a (R j w)
      rw [← clip (R j w),wickVertexDyadic_event_multiplier E hB ha,hFix]
    have hf : IsBoundedBorel (f j) := bbMul (narrow_borel c s j) (narrow_borel c s j)
    have hg := wide_borel c j
    exact ⟨step hf hg (fun x => (broad_window_clip c s j x).1),
      step hg hf (fun x => (broad_window_clip c s j x).2)⟩
  unfold T
  rw [newton_colour_finite hd hBound I (fun j hj => ⟨hFirst j hj,((mem j).mp hj).2⟩) hOff]
  change E.P B (U v + _) = U v + _
  rw [map_add,hU,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul,map_add,(hPart j hj).1,(hPart j hj).2]

end QG.Scalar.Dynamics.Radiation
