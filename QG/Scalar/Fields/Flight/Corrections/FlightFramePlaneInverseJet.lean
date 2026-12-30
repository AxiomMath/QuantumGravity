import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMatrix
import QG.Scalar.Geometry.MassVariation.MassRayValueCoefficientCutoff

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian
open scoped ContDiff

theorem flight_frame_plane_inverse_jet (c : Constants) (H : DensityValues) {ψ : ℝ}
    (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3))
    (n : Axis → ℝ) (hn : n ≠ 0) (i j : AuxiliarySlot) :
    ContDiffAt ℝ ∞ (fun z : ValueCoordinates × (Axis → ℝ) =>
      (flightFramePlaneMatrix c (DensityValues.ofCoords z.1) z.2)⁻¹ i j) (H.coords,n) := by
  let base : ValueCoordinates × (Axis → ℝ) := (H.coords, n)
  let V (z : ValueCoordinates × (Axis → ℝ)) := DensityValues.ofCoords z.1
  let D (a : AuxiliarySlot → ℝ) (z : ValueCoordinates × (Axis → ℝ)) := flightFramePlaneAux z.2 a
  have hV : V base = H := by cases H; rfl
  have hProj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ValueCoordinates × (Axis → ℝ) → Axis → E} (hf : ContDiffAt ℝ ∞ f base) (k : Axis) :
      ContDiffAt ℝ ∞ (fun z => f z k) base :=
    ((ContinuousLinearMap.proj (R := ℝ) k) : (Axis → E) →L[ℝ] E).contDiff.contDiffAt.comp base hf
  have hVSmooth : DensityValuesSmoothAt V ∞ base := by
    constructor
    · intro k l
      exact hProj (hProj contDiffAt_fst.fst k) l
    · exact contDiffAt_fst.snd.fst
    · intro k
      exact hProj contDiffAt_fst.snd.snd k
  have hN (k : Axis) : ContDiffAt ℝ ∞ (fun z : ValueCoordinates × (Axis → ℝ) => z.2 k) base :=
    hProj contDiffAt_snd k
  have hDSmooth (a : AuxiliarySlot → ℝ) : DensityRatesSmoothAt (D a) ∞ base := by
    constructor
    · intro k l m
      exact ((hN k).mul contDiffAt_const).mul contDiffAt_const
    · intro k l
      exact (((hN k).mul contDiffAt_const).add ((hN l).mul contDiffAt_const)).sub
        (contDiffAt_const.mul (ContDiffAt.sum fun m _ => (hN m).mul contDiffAt_const))
    · exact contDiffAt_const
    · intro k
      exact contDiffAt_const
    · intro k
      exact (hN k).mul contDiffAt_const
    · intro k l
      exact (hN k).mul contDiffAt_const
  have hMetricDet : 0 < (V base).metric.det := by
    rw [hV, hH, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    positivity
  let M (z : ValueCoordinates × (Axis → ℝ)) := flightFramePlaneMatrix c (V z) z.2
  have hEntry (k l : AuxiliarySlot) :
      ContDiffAt ℝ ∞ (fun z => M z k l) base :=
    (densityRatePair_smooth c hVSmooth (hDSmooth (Pi.single l 1))
      (hDSmooth (Pi.single k 1)) hMetricDet).add
        (densityRatePair_smooth c hVSmooth (hDSmooth (Pi.single k 1))
          (hDSmooth (Pi.single l 1)) hMetricDet)
  have hMDet : (M base).det ≠ 0 := by
    change (flightFramePlaneMatrix c (V base) n).det ≠ 0
    rw [hV]
    exact isUnit_iff_ne_zero.mp (flight_frame_plane_nonsingular c H hψ hH n hn)
  have hDet {A : ValueCoordinates × (Axis → ℝ) → Matrix AuxiliarySlot AuxiliarySlot ℝ}
      (hA : ∀ k l, ContDiffAt ℝ ∞ (fun z => A z k l) base) :
      ContDiffAt ℝ ∞ (fun z => (A z).det) base := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ =>
      contDiffAt_const.mul (contDiffAt_prod fun k _ => hA (σ k) k)
  change ContDiffAt ℝ ∞ (fun z => (M z)⁻¹ i j) base
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((hDet hEntry).inv hMDet).mul
  apply hDet
  intro k l
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hk] using hEntry k l

end QG.Scalar.Fields
