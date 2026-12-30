import QG.ScalarModel.Processes
import QG.Scalar.Measurements.Stations.Writing.StationWriterResolvent
import Mathlib.Tactic.NoncommRing

/-! Exact normalization of a column using the writer resolvent. -/

noncomputable section

open QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The normalized column and its residual have adjoint squares summing to the identity. -/
theorem stationChoiNormalize {H K : Hilbert} (A : Between H K)
    (M : Algebra H) (h : A.adjoint.comp A ∈ generated M) :
    let R := (2 : ℝ) • stationWriterInv A
    R ∈ generated M ∧
      (A.comp R).adjoint.comp (A.comp R) + (1 - R).adjoint * (1 - R) = 1 := by
  let B : Op H := A.adjoint.comp A
  let S : Op H := 1 + B
  let I : Op H := stationWriterInv A
  have hSI : S * I = 1 := mul_stationWriterInv A
  have hIS : I * S = 1 := stationWriterInv_mul A
  dsimp only
  rw [two_smul ℝ]
  let R : Op H := I + I
  change R ∈ generated M ∧
    (A.comp R).adjoint.comp (A.comp R) + (1 - R).adjoint * (1 - R) = 1
  constructor
  · intro T hT
    have hBT : Commute B T := h T hT
    have hST : Commute S T := (Commute.one_left T).add_left hBT
    have hIT : Commute I T := calc
      I * T = I * T * (S * I) := by rw [hSI, mul_one]
      _ = I * (T * S) * I := by simp only [mul_assoc]
      _ = I * (S * T) * I := by rw [hST.eq]
      _ = (I * S) * T * I := by simp only [mul_assoc]
      _ = T * I := by rw [hIS, one_mul]
    exact hIT.add_left hIT
  · have hB : B.adjoint = B := A.isPositive_adjoint_comp_self.isSelfAdjoint
    have hS : S.adjoint = S := by
      simp only [S, map_add, ContinuousLinearMap.adjoint_one, hB]
    have hAdj : I.adjoint * S = 1 := by
      have hAdj := congrArg (fun T : Op H => star T) hSI
      simpa only [star_mul, star_one, ContinuousLinearMap.star_eq_adjoint, hS] using hAdj
    have hI : I.adjoint = I := calc
      I.adjoint = I.adjoint * (S * I) := by rw [hSI, mul_one]
      _ = (I.adjoint * S) * I := by rw [mul_assoc]
      _ = I := by rw [hAdj, one_mul]
    have hR : R.adjoint = R := by simp only [R, map_add, hI]
    have hRS : R * S = 1 + 1 := by simp only [R, add_mul, hIS]
    rw [ContinuousLinearMap.adjoint_comp, hR, map_sub, ContinuousLinearMap.adjoint_one, hR,
      ContinuousLinearMap.comp_assoc R A.adjoint (A.comp R),
      ← ContinuousLinearMap.comp_assoc A.adjoint A R]
    change R * (B * R) + (1 - R) * (1 - R) = 1
    calc
      _ = (R * S) * R + 1 - (R + R) := by dsimp only [S]; noncomm_ring
      _ = 1 := by rw [hRS, add_mul, one_mul, add_comm (R + R) 1, add_sub_cancel_right]

end QG.Scalar.Measurements.Stations
