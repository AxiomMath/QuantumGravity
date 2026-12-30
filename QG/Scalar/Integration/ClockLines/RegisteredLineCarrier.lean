import QG.Scalar.Integration.ClockLines.RegisteredCarrierPairs
import QG.Scalar.Integration.ClockLines.RegisteredLineReversal
import QG.Scalar.Integration.ClockLines.RegisteredLineSplit

/-! Carrier tests on both summands before clock installation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.BodyPlacement (Supported)
open private carrier_mate inversePlacedMap from QG.Scalar.Integration.ClockLines.RegisteredCarrierPairs
open private blockMate_pair from QG.Scalar.Integration.ClockLines.RegisteredLineReversal
open private supportedSpace from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants}

local notation "X" => (elementaryInputs c).witness
local notation "M" => (X).θ.boundary.symmetry.mate

/-- The original and positive-added carrier tests give the full pair test.
Reversal transfers the positive test to the negative-added summand. -/
theorem LineSplit.carrierPairs {P : Op completedHilbert} (K : LineSplit c P)
    (Z : RegisteredClockBlocks) (j : ℕ) (V : FactorMap (elementaryBoundary c))
    (hReversal : ∀ v y, M (Z.put j ((Z.join j).pair v y)) =
      Z.put j ((Z.join j).pair (M v) (lineReflection Z.line y)))
    (hOriginal : Z.CarrierPairSupport V j P)
    (hAdded : Z.CarrierPairSupport V j K.positive) :
    ∀ v y, Supported X (Z.inversePlaced V.map j ((Z.join j).pair v y))
      (fun _ k _ => CarrierLegs c j k) := by
  let T := inversePlacedMap Z V.map j
  let test : ∀ n, ScalarModel.Shell n → Spins n → Prop := fun _ k _ => CarrierLegs c j k
  have hCutMate (w : (Z.H j).E) :
      Z.blockMate c j (Z.cut j w) = Z.cut j (Z.blockMate c j w) := by
    let U : Set ℝ := {t | 3 * Δ Z.s j < |t|}
    have hU : MeasurableSet U := measurableSet_lt measurable_const continuous_abs.measurable
    have hNeg : (fun t : ℝ => -t) ⁻¹' U = U := by ext t; simp [U]
    have h := Z.blockMate_position c j hReversal U hU w
    rw [hNeg] at h
    exact h
  have hMate (w : (Z.H j).E) : T (Z.blockMate c j w) = M (T w) := by
    change V.map.symm (Z.put j (Z.cut j (Z.blockMate c j w))) =
      M (V.map.symm (Z.put j (Z.cut j w)))
    rw [← hCutMate w, (Z.lineReverses c j hReversal).place]
    exact V.inverse.symmetry.2.2.1 _
  have hPairMate (v : completedHilbert.E) (y : Z.line.H.E) :
      M (T ((Z.join j).pair v y)) = T ((Z.join j).pair (M v) (lineReflection Z.line y)) := by
    rw [← hMate, blockMate_pair Z c j hReversal]
  have hm : Function.Involutive M := (X).θ.boundary.symmetry.involutive
  have hNegative (v : completedHilbert.E) (y : Z.line.H.E) :
      Supported X (T ((Z.join j).pair (K.negative v) y)) test := by
    have hExchange (u : completedHilbert.E) : M (K.positive u) = K.negative (M u) :=
      K.exchange u
    have hBack : M (K.negative v) = K.positive (M v) :=
      (congrArg (fun w => M (K.negative w)) (hm v).symm).trans
        ((congrArg M (hExchange (M v)).symm).trans (hm (K.positive (M v))))
    have h : Supported X (T ((Z.join j).pair (K.positive (M v)) (lineReflection Z.line y))) test :=
      hAdded (M v) (lineReflection Z.line y)
    rw [← hBack, ← hPairMate] at h
    exact (hm (T ((Z.join j).pair (K.negative v) y))) ▸ carrier_mate h
  intro v y
  let f := T.comp (pairWith (Z.join j) y)
  let S := supportedSpace X test
  have hP : f (P v) ∈ S := hOriginal v y
  have hA : f (K.positive v) ∈ S := hAdded v y
  have hN : f (K.negative v) ∈ S := hNegative v y
  have hSum : P v + K.positive v + K.negative v = v := DFunLike.congr_fun K.complete v
  change f v ∈ S
  rw [← hSum, map_add, map_add]
  exact S.add_mem (S.add_mem hP hA) hN

end QG.Scalar.Integration.RegisteredClockBlocks
