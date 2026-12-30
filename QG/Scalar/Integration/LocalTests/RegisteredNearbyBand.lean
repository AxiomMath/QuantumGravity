import QG.Scalar.Integration.LocalTests.RegisteredNearbyFull
import QG.Scalar.Integration.LocalTests.RegisteredNearbyScreen
import QG.Scalar.Integration.LocalTests.RegisteredBandSpecies
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

/-! Compress the full position operator to the band and then tensor
with the identity. On vectors in the band, the result is the literal
outgoing band projection of the full position operator. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace ComplexOrder

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Bump)
open RegisteredSplitting.ColourSeries

open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private split left right from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.BandFockProduct
open private vac_region vacuum_left from QG.Scalar.Integration.LocalTests.RegisteredBandLift
open private inRegion_act from QG.Scalar.Integration.LocalTests.RegisteredBandMotion
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private def bandInclusion (c : Constants) (V : Set Space3) :
    (bandSpace c V).E →L[ℂ] completedHilbert.E :=
  (sharpOffBand (housingSectors (base c)) Vᶜ).subtypeL

/-- The physical sixteen-leg test as an operator on the band alone. -/
def nearbyBand (c : Constants) (V : Set Space3) (g : Bump) (D : ℝ) : Op (bandSpace c V) :=
  (bandInclusion c V).adjoint.comp ((nearbyFull (base c) g D).comp (bandInclusion c V))

variable {c : Constants} {V : Set Space3} (hV : MeasurableSet V) (g : Bump) (D : ℝ)

theorem nearbyBand_nonneg (c : Constants) (V : Set Space3) : 0 ≤ nearbyBand c V g D :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (nearbyFull_nonneg (base c) g D)).adjoint_conj
      (bandInclusion c V))

theorem nearbyBand_norm (c : Constants) (V : Set Space3) : ‖nearbyBand c V g D‖ ≤ 1 := by
  let U := bandInclusion c V
  have hU : ‖U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound U zero_le_one fun v =>
    (one_mul ‖v‖).symm.le
  have hA : ‖U.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hU
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  refine (U.adjoint.le_of_opNorm_le hA _).trans ?_
  rw [one_mul]
  exact (nearbyFull (base c) g D).le_of_opNorm_le (nearbyFull_norm (base c) g D) (U v)

/-- The projection is confined to the tested legs. All other legs are spectators. -/
def nearbyLift (c : Constants) {V : Set Space3} (hV : MeasurableSet V) (g : Bump) (D : ℝ) :
    Op completedHilbert :=
  bandLift c hV (nearbyBand c V g D)

theorem nearbyLift_nonneg (c : Constants) : 0 ≤ nearbyLift c hV g D := by
  let T := nearbyBand c V g D
  have hT := nearbyBand_nonneg g D c V
  refine ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_def'.mpr
    ⟨bandLift_selfAdjoint hV (IsSelfAdjoint.of_nonneg hT), ?_⟩)
  intro v
  have h := (split (x := base c) hV).right.cp 1 (fun _ _ => T)
    (fun u => by
      simp only [Fin.sum_univ_one]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right (u 0)) (fun _ => v)
  simp only [Fin.sum_univ_one] at h
  have hh : 0 ≤ ⟪v, nearbyLift c hV g D v⟫_ℂ := h
  change 0 ≤ RCLike.re ⟪nearbyLift c hV g D v,v⟫_ℂ
  rw [inner_re_symm]
  exact (Complex.nonneg_iff.mp hh).1

theorem nearbyLift_read {w : completedHilbert.E} (hw : InRegion (base c) V w) :
    nearbyLift c hV g D w = bandScreen c V (nearbyFull (base c) g D w) := by
  let z := nearbyBand c V g D (right hV hw)
  have hz : InRegion (base c) V (bandInclusion c V z) :=
    InRegion.mono (base c) (inRegion_of_offBand (c := c) hV.compl z.property) (by simp)
  have he : nearbyLift c hV g D (join hV (vac_region c Vᶜ) hw) =
      join hV (vac_region c Vᶜ) hz :=
    (split (x := base c) hV).second (nearbyBand c V g D)
      (left hV (vac_region c Vᶜ)) (right hV hw)
  rw [vacuum_left hV hw, vacuum_left hV hz] at he
  rw [he]
  let K := sharpOffBand (housingSectors (base c)) Vᶜ
  let : CompleteSpace K := (bandSpace c V).complete
  change K.subtypeL (K.subtypeL.adjoint (nearbyFull (base c) g D w)) = _
  rw [K.adjoint_subtypeL]
  rfl

theorem nearbyLift_count (n : ℕ) (w : completedHilbert.E) (hw : InRegion (base c) V w) :
    nearbyLift c hV g D ((base c).F.number.P (Iic (n:ℝ)) w) =
      (base c).F.number.P (Iic (n:ℝ)) (nearbyLift c hV g D w) := by
  have hp : InRegion (base c) V ((base c).F.number.P (Iic (n:ℝ)) w) :=
    inRegion_project hw ShellObservable.number measurableSet_Iic
  rw [nearbyLift_read hV g D hp, nearbyLift_read hV g D hw]
  exact DFunLike.congr_fun ((bandScreen_count c hV n).mul_left
    (nearbyFull_count (base c) g D measurableSet_Iic)).eq w

theorem nearbyLift_motion {U : Set ℝ} (hV : MeasurableSet {p : Space3 | frequency c p ∈ U})
    (M : RadialMotion) (w : completedHilbert.E) (hw : InRegion (base c) {p | frequency c p ∈ U} w) :
    nearbyLift c hV g D (M.act (base c) w) = M.act (base c) (nearbyLift c hV g D w) := by
  have hIso (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) : frequency c (R p) ∈ U ↔ frequency c p ∈ U := by
    simp only [frequency, R.norm_map]
  rw [nearbyLift_read hV g D (inRegion_act hV hIso M hw), nearbyLift_read hV g D hw,
    nearbyFull_motion (base c) g D M w]
  exact bandScreen_motion hV M _

theorem nearbyLift_decay {D : ℝ} (hD : D ≠ 0) (out : Bool)
    (w : completedHilbert.E) (hw : InRegion (base c) V w) :
    Tendsto (fun t => nearbyLift c hV g D ((base c).F.free t w)) (times out) (𝓝 0) := by
  have h := ((bandScreen c V).continuous.tendsto 0).comp
    ((nearbyFull_free (base c) g hD w).mono_left (times_le_cocompact out))
  rw [map_zero] at h
  exact h.congr fun t => (nearbyLift_read hV g D (inRegion_free hw t)).symm

end QG.Scalar.Integration.RegisteredNearby
