import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadRowTransfer

/-! The compressed correction enlarges the energy band by three sixteenths. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering ContinuousLinearMap
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (Position)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (band middle middle_count)
open QG.Scalar.Laboratory (newtonColourBand newtonColourVisible newtonColourDifference)
open private guard guard_count from QG.Scalar.Integration.LocalTests.RegisteredColourInterior
open private colourGuard_event from QG.Scalar.Fields.Newton.Profiles.NewtonColourPosition
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
  {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}

/-- The compressed correction spends one band margin on each position test
and one on the difference of the raw row and the finite visible sum. -/
theorem broad_correction_transfer (Y : NewtonRows Z visible Ec δ a) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ p : ℝ, 0 ≤ p →
      ∀ (t b : Bool) (stage : ℕ → ℕ) {first : ℕ} {near : ℕ → Op completedHilbert},
        Position c first near → ∀ {j : ℕ}, first ≤ j → ∀ {w : ℝ},
        w ≤ 1 → NewtonPositionTransfer c j (near j) w →
        let Q := E.P (Icc 0 (64 * (c.mass * r j)))
        ∀ (n : ℕ) (v : completedHilbert.E), finiteCount (base c) n v →
          E.P (newtonColourBand d p) v = v → Q v = v →
          let R := newtonColourDifference c visible stage (Y.K b) (Y.A t b) near d n j
          E.P (newtonColourBand d (p + 3/16)) (Q (R v)) = Q (R v) := by
  intro E
  filter_upwards [broad_row_transfer Y, broad_near_transfer c] with d hRow hTransfer
  intro p hp t b stage first near hNear j hj w hw hWidth Q n v hCount hBand hQv R
  let P := guard c visible stage j
  let M := middle c visible stage j
  let B := Q * near j * Q
  let T := newtonColourVisible c visible stage (Y.K b) d n
  let A := Y.A t b n j - T
  let U := Icc 0 (64 * (c.mass * r j))
  have hMiddle : M = P * E.P (band c j) := by
    change outerSubtractionProjection completedSectors c visible (r j)
      ((stage j : ℝ)^(-3/4 : ℝ)) * E.P (band c j) = _
    rw [neg_div]
    rfl
  have hPComm {I : Set ℝ} (hI : MeasurableSet I) : Commute (E.P I) P :=
    (colourGuard_event c visible stage j hI).symm
  have hPEvent {I : Set ℝ} (hI : MeasurableSet I) (z : completedHilbert.E) :
      E.P I (P z) = P (E.P I z) :=
    DFunLike.congr_fun (hPComm hI).eq z
  have hBandMeas : MeasurableSet (band c j) := measurableSet_Icc
  have hMComm {I : Set ℝ} (hI : MeasurableSet I) : Commute (E.P I) M := by
    rw [hMiddle]
    apply (hPComm hI).mul_right
    change E.P I * E.P (band c j) = E.P (band c j) * E.P I
    rw [← E.inter _ _ hI hBandMeas, ← E.inter _ _ hBandMeas hI, inter_comm]
  have hMFix {q : ℝ} {z : completedHilbert.E}
      (hz : E.P (newtonColourBand d q) z = z) :
      E.P (newtonColourBand d q) (M z) = M z :=
    (DFunLike.congr_fun (hMComm (I := newtonColourBand d q) measurableSet_Icc).eq z).trans
      (congrArg M hz)
  have hPFix {q : ℝ} {z : completedHilbert.E}
      (hz : E.P (newtonColourBand d q) z = z) :
      E.P (newtonColourBand d q) (P z) = P z :=
    (hPEvent (I := newtonColourBand d q) measurableSet_Icc z).trans (congrArg P hz)
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hRadius : 0 < r j := by unfold r; positivity
  have hSub : band c j ⊆ U :=
    Icc_subset_Icc (by positivity) (by nlinarith only [mul_pos hMass hRadius])
  have hQMOp : Q * M = M := by
    change E.P U * M = M
    rw [hMiddle, ← mul_assoc, (hPComm (I := U) measurableSet_Icc).eq, mul_assoc,
      ← E.inter _ _ measurableSet_Icc hBandMeas, inter_eq_right.mpr hSub]
  have hQM (z : completedHilbert.E) : Q (M z) = M z :=
    DFunLike.congr_fun hQMOp z
  have hMQ (z : completedHilbert.E) : M (Q z) = M z :=
    (DFunLike.congr_fun (hMComm (I := U) measurableSet_Icc).eq.symm z).trans (hQM z)
  have hQEvent (z : completedHilbert.E) : Q (P z) = P (Q z) :=
    hPEvent (I := U) measurableSet_Icc z
  have hQPv : Q (P v) = P v := (hQEvent v).trans (congrArg P hQv)
  have hCompressed : Q (R v) = P (B (M (A (M (B (P v)))))) := by
    change Q (P (near j (M (A (M (near j (P v))))))) =
      P (Q (near j (Q (M (A (M (Q (near j (Q (P v))))))))))
    rw [hQEvent, hQPv, hMQ, hQM]
  let x := M (B (P v))
  have hCountP : finiteCount (base c) n (P v) := guard_count c visible stage j hCount
  have hCountB : finiteCount (base c) n (B (P v)) :=
    (newton_colour_position_bound hNear hj).2 n (P v) hCountP
  have hCountX : finiteCount (base c) n x := middle_count c visible stage j hCountB
  have hBandX : E.P (newtonColourBand d (p + 1/16)) x = x :=
    hMFix (hTransfer hw hWidth (P v) (hPFix hBand))
  obtain ⟨hRaw, hVisible⟩ := hRow (p + 1/16) (by linarith only [hp])
    t b stage n x hCountX hBandX
  have hBandA : E.P (newtonColourBand d ((p + 1/16) + 1/16)) (A x) = A x := by
    change E.P (newtonColourBand d ((p + 1/16) + 1/16)) (Y.A t b n j x - T x) =
      Y.A t b n j x - T x
    rw [map_sub, hRaw j, show E.P (newtonColourBand d ((p + 1/16) + 1/16)) (T x) =
      T x from hVisible d]
  have hOut := hPFix (hTransfer hw hWidth (M (A x)) (hMFix hBandA))
  rw [hCompressed]
  simpa only [show ((p + 1/16) + 1/16) + 1/16 = p + 3/16 by ring] using hOut

end QG.Scalar.Dynamics.Radiation
