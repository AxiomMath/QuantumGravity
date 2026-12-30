import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTranslationCut
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

/-! Momentum commutation on a fixed positive slice. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.SpatialInput (translate)
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum
open private rowMomentum_eq from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
set_option quotPrecheck false

/-- Translation commutation on the fixed vectors of a slice projection
implies commutation with every physical momentum cut on those vectors. -/
theorem lineSliceMomentum {c : Constants} (x : Realized c) (K T : Op x.H)
    (hp : Body.project K) (ha : AngularActions (x := x) K)
    (shift : ∀ (Y : Space3) v, K v = v →
      T (translate x Y v) = translate x Y (T v)) :
    ∀ U : Set Space3, MeasurableSet U → ∀ v, K v = v →
      T (x.F.charge.P (Prod.snd ⁻¹' U) v) = x.F.charge.P (Prod.snd ⁻¹' U) (T v) := by
  have hCuts (U : Set Space3) (hU : MeasurableSet U) :
      Commute K ((momentumSpectral x).P U) := by
    change Commute K (QG.Scalar.Binding.RowMomentum.cut x U)
    exact ha.momentum _ ((measurable_const_smul (c.length / c.hbar)) hU)
  have hTranslate (Y : Space3) : Commute K (translate x Y) := by
    rw [← lineCharacters_translate x Y]
    exact QG.Scalar.Microscopic.clockProjection_boundedCommutes (momentumSpectral x) ⟨hp.2, hp.1⟩
      hCuts (lineCharacters.bb Y)
  have hProduct (Y : Space3) : Commute (translate x Y) (T * K) := by
    apply ContinuousLinearMap.ext
    intro v
    change translate x Y (T (K v)) = T (K (translate x Y v))
    have hKv : K (K v) = K v := DFunLike.congr_fun hp.2 v
    have hComm : K (translate x Y v) = translate x Y (K v) :=
      DFunLike.congr_fun (hTranslate Y).eq v
    rw [hComm]
    exact (shift Y (K v) hKv).symm
  intro U hU v hv
  let W := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
  have hW : MeasurableSet W := (measurable_const_smul (c.hbar / c.length)) hU
  have h := (lineTranslation_cut x (T * K) hProduct W hW).symm
  rw [rowMomentum_eq (x := x) U] at h
  let C := x.F.charge.P (Prod.snd ⁻¹' U)
  have hKc : K (C v) = C (K v) := DFunLike.congr_fun (ha.momentum U hU).eq v
  have hTc : T (K (C v)) = C (T (K v)) := DFunLike.congr_fun h.eq v
  rw [hKc, hv] at hTc
  exact hTc

end QG.Scalar.Integration.RegisteredClockBlocks
