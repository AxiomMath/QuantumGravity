import QG.Scalar.Fields.Flight.Columns.FlightFrameCrossZero
import QG.Scalar.Fields.Flight.Columns.FlightFrameCrossJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra

noncomputable section

open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Op" => FourierLp →L[ℂ] FourierLp

theorem flight_frame_cross_scale (c : Constants) (z : Space3 → Jet) (H : Space3 → DensityValues)
    (hValue : ∀ x, 0 < flightFrameRoot (H x) ∧
      (H x).metric = flightFrameRoot (H x)^4 • (1:Mat3) ∧
      0 < 1+(H x).lapseCorrection)
    (hz : ∀ x, ∃ A : DensityRates, z x = ((H x).coords,A.entry))
    (s b : Bool) {l : ℝ} (hl : 2 ≤ l) {j : Component} (hj : j ≠ sc) :
    let F := flightFrameFreeColumn
    (l:ℂ)^2 • ((F s l)ᴴ * (flightFrameJetMatrix c z l * F b l)) sc j =
      ((F s l)ᴴ * (flightFrameCrossJet c z * F b l)) sc j := by
  intro F
  have hStarZero : star (0 : Op) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
  have hSmulZero (w : ℂ) := smul_zero (A := Op) w
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  let D : Op := F s l r sc
  let E : Op := F b l a j
  let M : Op := flightFrameJetMatrix c z l r a
  let N : Op := flightFrameCrossJet c z r a
  change (l:ℂ)^2 • (star D * (M * E)) = star D * (N * E)
  by_cases hd : D = 0
  · simp only [hd, hStarZero, zero_mul, hSmulZero]
  by_cases he : E = 0
  · simp only [he, mul_zero, hSmulZero]
  have hScale : (l:ℂ)^2 • M = N := by
    dsimp only [M,N,flightFrameJetMatrix,flightFrameCrossJet,Matrix.of_apply]
    by_cases hw : flightFrameJetWeight r = 0 ∧ flightFrameJetWeight a = 1
    · rw [ite_eq_left hw, smul_smul]
      have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      simp only [flightFrameJetScale, hw.1, hw.2, Nat.mul_zero, pow_zero, one_mul, Nat.mul_one,
        inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hl₀), one_smul]
    · have hEntry : (fun x => (flightFrameJetEntry c z r a x : ℂ)) = (fun _ => 0) := by
        funext x
        obtain ⟨A,hz'⟩ := hz x
        rw [flight_frame_cross_zero c z x (H x) (hValue x).1 (hValue x).2.1 A hz'
          s b l hj r a hd he hw, Complex.ofReal_zero]
      rw [ite_eq_right hw, hEntry, flight_frame_position_const,
        zero_smul ℂ (ContinuousLinearMap.id ℂ FourierLp), hSmulZero, hSmulZero]
  apply ContinuousLinearMap.ext
  intro u
  have hAt := DFunLike.congr_fun hScale (E u)
  change (l:ℂ)^2 • M (E u) = N (E u) at hAt
  change (l:ℂ)^2 • (star D) (M (E u)) = (star D) (N (E u))
  rw [← map_smul, hAt]

end QG.Scalar.Fields
