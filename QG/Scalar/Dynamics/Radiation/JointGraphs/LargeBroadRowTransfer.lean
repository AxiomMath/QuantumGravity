import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergyTransfer
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Fields.Newton.Profiles.NewtonColourInterior
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite

/-! The full raw and visible rows, and the compressed position test,
share the same energy-band margin. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering ContinuousLinearMap
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (newtonColourBand newtonColourVisible)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
  {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}

/-- The raw row and the finite visible sum both enlarge the energy band
by at most one sixteenth on every finite-count input. -/
theorem broad_row_transfer (Y : NewtonRows Z visible Ec δ a) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ p : ℝ, 0 ≤ p →
      ∀ (t b : Bool) (stage : ℕ → ℕ) (n : ℕ) (v : completedHilbert.E),
        finiteCount (base c) n v → E.P (newtonColourBand d p) v = v →
        (∀ j, let y := Y.A t b n j v; E.P (newtonColourBand d (p+1/16)) y = y) ∧
        (∀ D : ℝ, let T := newtonColourVisible c visible stage (Y.K b) D n;
          E.P (newtonColourBand d (p+1/16)) (T v) = T v) := by
  classical
  intro E
  filter_upwards [broad_energy_transfer Z.window] with d hTransfer
  intro p hp t b stage n v hCount hBand
  constructor
  · intro j
    cases t
    · exact hTransfer p hp (fun _ => NewtonColourMask.one c) (Y.unmasked b j) n v hCount hBand
    · exact hTransfer p hp (Y.masks j) (Y.masked b j) n v hCount hBand
  · intro D T
    let Q : Op completedHilbert := E.P (newtonColourBand d (p+1/16))
    change Q (visibleSum c visible stage (Y.K b) (commonIndices c visible (128*D)) n v) =
      visibleSum c visible stage (Y.K b) (commonIndices c visible (128*D)) n v
    simp only [visibleSum, sum_apply]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    let P := outerVisibleCarrierProjection completedSectors c visible j stage
    let C := (base c).F.number.P (Iic (n : ℝ))
    change Q (P (Y.K b n j (P v))) = P (Y.K b n j (P v))
    have hCount' : finiteCount (base c) n (P v) :=
      (show C (P v) = P (C v) from
        DFunLike.congr_fun (visible_number_cut c visible j stage n).eq.symm v).trans
          (congrArg P hCount)
    have hBand' : E.P (newtonColourBand d p) (P v) = P v :=
      (DFunLike.congr_fun (visible_energy_cut c visible j stage
        (show MeasurableSet (newtonColourBand d p) from measurableSet_Icc)).eq.symm v).trans
          (congrArg P hBand)
    have hRow := hTransfer p hp (fun _ => NewtonColourMask.one c) (Y.common b j)
      n (P v) hCount' hBand'
    exact (DFunLike.congr_fun (visible_energy_cut c visible j stage
      (show MeasurableSet (newtonColourBand d (p+1/16)) from measurableSet_Icc)).eq.symm _).trans
        (congrArg P hRow)

/-- A compressed nearby test of width at most one has the same band margin
once the physical energy scale is large enough. -/
theorem broad_near_transfer (c : Constants) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ {p : ℝ} {j : ℕ} {near : Op completedHilbert} {w : ℝ},
      w ≤ 1 → NewtonPositionTransfer c j near w →
      let Q := E.P (Icc 0 (64*(c.mass*r j)))
      let B := Q*near*Q
      ∀ v, E.P (newtonColourBand d p) v = v →
        E.P (newtonColourBand d (p+1/16)) (B v) = B v := by
  intro E
  filter_upwards [eventually_ge_atTop (16000 : ℝ)] with d hd
  intro p j near w hw hTransfer Q B v hBand
  let I := newtonColourBand d p
  let J := newtonColourBand d (p+1/16)
  have hWidth : w ≤ d/16000 := hw.trans ((le_div_iff₀ (by norm_num)).mpr (by simpa using hd))
  have hSep (x : ℝ) (hx : x ∈ Jᶜ) (y : ℝ) (hy : y ∈ I) : w ≤ |x-y| := by
    simp only [J, I, newtonColourBand, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx hy
    apply hWidth.trans
    rcases hx with hx | hx
    · exact (show d/16000 ≤ -(x-y) by linarith only [hx, hy.1]).trans (neg_le_abs _)
    · exact (show d/16000 ≤ x-y by linarith only [hx, hy.2]).trans (le_abs_self _)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hI : MeasurableSet I := measurableSet_Icc
  have hZero := DFunLike.congr_fun (hTransfer hJ.compl hI hSep) v
  change E.P Jᶜ (B (E.P I v)) = 0 at hZero
  rw [show E.P I v = v from hBand] at hZero
  change E.P J (B v) = B v
  simpa only [hZero, add_zero] using outer_projection_compl E hJ (B v)

end QG.Scalar.Dynamics.Radiation
