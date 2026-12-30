import QG.Scalar.Fields.Flight.Instruments.FlightGroundLift
import QG.Scalar.Fields.Flight.Instruments.FlightGroundLimit
import QG.Scalar.Fields.Flight.Instruments.FlightGroundReduces
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedStrongAlgebra

/-! Approximate the comparison unitaries by contractions commuting
exactly with a finite Weyl plane and the unused equipment. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Approximation Recognition QG.Scalar.Laboratory.MarkedDensity

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {n : ℕ}

/-- A contraction compressed to the Gaussian ground and reinstated on
the spectator commutes with the plane. It also commutes with every
operator commuting with the initial contraction and the plane. -/
private theorem flight_plane_compress (A : PlaneAction H n)
    (U : Op H) (hU : ‖U‖ ≤ 1) :
    let E := A.includeGround.toContinuousLinearMap
    ∃ V : Op H, ‖V‖ ≤ 1 ∧
      (∀ z, Commute V (unitaryOp (A.W z))) ∧
      (∀ B, (∀ z, Commute B (unitaryOp (A.W z))) → Commute B U → Commute B V) ∧
      ∀ z v, V (A.W z (E v)) = A.W z (E (E.adjoint (U (E v)))) := by
  intro E
  let P : Op H := E.comp E.adjoint
  let T : Op A.spectator := E.adjoint.comp (U.comp E)
  have hT : ‖T‖ ≤ 1 := by
    have he : ‖E‖ ≤ 1 := A.includeGround.norm_toContinuousLinearMap_le
    have he' : ‖E.adjoint‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map E).trans_le he
    have hUE : ‖U.comp E‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hU).trans he)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) he').trans hUE)
  obtain ⟨V,hV,hOrbit⟩ := flight_ground_lift A T
  have hTotal : Total (fun p : PhaseSpace n × A.spectator.E => A.W p.1 (E p.2)) :=
    (totalSpan _).mpr A.orbit_total
  refine ⟨V,hV.trans hT,?_,?_,hOrbit⟩
  · intro z
    apply onTotal hTotal
    rintro ⟨a,v⟩
    change V (A.W z (A.W a (A.includeGround v))) = A.W z (V (A.W a (A.includeGround v)))
    rw [hOrbit,A.mul,map_smul,hOrbit,A.mul]
  intro B hB hBU
  have hP : Commute B P := flight_ground_reduces A B hB
  have hE (v : A.spectator.E) : P (E v) = E v :=
    congrArg E (DFunLike.congr_fun A.includeGround.adjoint_comp_self v)
  have hBE (v : A.spectator.E) : E (E.adjoint (B (E v))) = B (E v) :=
    (DFunLike.congr_fun hP.eq.symm (E v)).trans (congrArg B (hE v))
  have hLine (z : PhaseSpace n) (v : H.E) : B (A.W z v) = A.W z (B v) :=
    DFunLike.congr_fun (hB z).eq v
  apply onTotal hTotal
  rintro ⟨z,v⟩
  change B (V (A.W z (A.includeGround v))) = V (B (A.W z (A.includeGround v)))
  rw [hOrbit,hLine,hLine]
  change A.W z (B (P (U (E v)))) = V (A.W z (B (E v)))
  rw [← hBE v]
  change _ = V (A.W z (A.includeGround _))
  rw [hOrbit]
  apply congrArg (A.W z)
  change B (P (U (E v))) = P (U (E (E.adjoint (B (E v)))))
  rw [hBE]
  exact DFunLike.congr_fun (hP.mul_right hBU).eq (E v)

/-- Strong commutation on the Weyls gives a strong approximation
by the exact commutant. The same approximants serve every bounded
drive and every insertion supported on this plane and the equipment. -/
theorem flight_plane_commute (A : PlaneAction H n)
    (U : ℕ → Op H) (hu : ∀ i, ‖U i‖ ≤ 1)
    (h : ∀ z v, Tendsto (fun i => U i (A.W z v) - A.W z (U i v)) atTop (𝓝 0)) :
    ∃ V : ℕ → Op H, (∀ i, ‖V i‖ ≤ 1) ∧
      (∀ i z, Commute (V i) (unitaryOp (A.W z))) ∧
      (∀ i B, (∀ z, Commute B (unitaryOp (A.W z))) → Commute B (U i) → Commute B (V i)) ∧
      ∀ v, Tendsto (fun i => U i v - V i v) atTop (𝓝 0) := by
  choose V hV hW hB hOrbit using fun i => flight_plane_compress A _ (hu i)
  refine ⟨V,hV,hW,hB,?_⟩
  let E := A.includeGround.toContinuousLinearMap
  have hTotal : Total (fun p : PhaseSpace n × A.spectator.E => A.W p.1 (E p.2)) :=
    (totalSpan _).mpr A.orbit_total
  have hBound (i : ℕ) : ‖U i - V i‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hu i) (hV i)).trans (by norm_num))
  refine markedStrongOnTotal hTotal (T := 0) (A := fun i => U i - V i) zero_le_two hBound ?_
  rintro ⟨z,v⟩
  have h₀ : Tendsto (fun i => U i (E v) - E (E.adjoint (U i (E v)))) atTop (𝓝 0) :=
    flight_ground_limit A U hu h v
  have h₁ := (h z (E v)).add (((A.W z).continuous.tendsto 0).comp h₀)
  rw [map_zero,add_zero] at h₁
  exact h₁.congr fun i => by
    change _ + A.W z (U i (E v) - E (E.adjoint (U i (E v)))) =
      U i (A.W z (E v)) - V i (A.W z (E v))
    rw [map_sub,hOrbit]
    abel

end QG.Scalar.Fields
