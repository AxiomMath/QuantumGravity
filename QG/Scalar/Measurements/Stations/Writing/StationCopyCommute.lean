import QG.Boson.Irreducible
import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

/-! The commutant of the amplified screen Weyl operators. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Witness

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.Enlargement (screenWeyl)
open private slice slice_left slice_right eq_of_slices from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private physicalSectors physicalWeyl_eq from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open private screenAmp screenAmp_valid from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

set_option autoImplicit false

variable {H K Y : Hilbert} {ħ : ℝ}

/-- Commutation with every amplified screen Weyl forces every spectator
slice to act by a scalar on the field. -/
theorem stationCopyCommute (F : Fock H ħ) (J : Split H K Y) (T : Op Y)
    (ht : ∀ u, Commute T (J.left.pull (unitaryOp (screenWeyl F u)))) :
    ∀ A, Commute T (J.left.pull A) := by
  intro A
  change T * J.left.pull A = J.left.pull A * T
  apply eq_of_slices J
  intro u v
  rw [slice_right, slice_left]
  have hOrdinary (f : Amp) (hf : Amplitude f) (a : H.E) :
      slice J T u v ((physicalSectors F).displacement f a) =
        (physicalSectors F).displacement f (slice J T u v a) := by
    let q := dialScreenPoint f hf
    have hLabel : screenAmp q =ᵐ[volume] f := frameRep_ampLp hf
    have hW : screenWeyl F q = (physicalSectors F).displacement f := by
      rw [screenWeyl, physicalWeyl_eq F (screenAmp_valid q)]
      exact (physicalSectors F).displacement_congr (screenAmp_valid q) hf hLabel
    have hComm := ht q
    rw [hW] at hComm
    let W := unitaryOp ((physicalSectors F).displacement f)
    have hSlice : slice J T u v * W = W * slice J T u v := by
      rw [← slice_right, ← slice_left]
      exact congrArg (fun B => slice J B u v) hComm.eq
    exact DFunLike.congr_fun hSlice a
  obtain ⟨c, hc⟩ := (physicalSectors F).ordinary_commutant (slice J T u v) hOrdinary
  apply ContinuousLinearMap.ext
  intro a
  change slice J T u v (A a) = A (slice J T u v a)
  rw [hc (A a), hc a, map_smul]

end QG.Scalar.Measurements.Stations
