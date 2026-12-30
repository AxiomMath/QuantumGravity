import QG.Scalar.Fields.Flight.Columns.FlightFrameAux
import QG.Scalar.Fields.Flight.Time.FlightFrameTestLoad
import QG.Scalar.Fields.Flight.Screen.FlightFrameDefectGraph
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates

/-! Recover the energy error of a velocity from the two weak
equations. Test the free equation on the exact residual and use
the weak inverse on the auxiliary error. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

theorem flight_frame_weak_recovery {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ),
    ∀ {y v W : Amp}, inBall G.radius y → SmoothEnergy y → xNorm 4 y ≤ δ →
    SmoothEnergy v → SmoothEnergy W → ∀ (a : Auxiliary 2) {L : ℝ}, 0 ≤ L →
    let H := fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,B.w (coordinates 2 y))
    (∀ d : TestAux, compactAux d →
      |H (coordinates 2 v,a) (0,includeAux 2 d)| ≤ L * dirichlet (testAux d)) →
    (∀ w : Amp, SmoothEnergy w →
      |2 * (pairAmp W w).re + H (coordinates 2 v,a) (coordinates 2 (vectorField w),0)| ≤
        L * (xNorm 2 (vectorField w) + xNorm 3 w)) →
    (normAmp (W - vectorField (G.linearization y v)))^2 ≤ C * L * (xNorm 4 W + xNorm 4 v) := by
  obtain ⟨δ,hδ,K,hK,load⟩ := flight_frame_test_load B
  obtain ⟨δ',hδ',M,hM,graph⟩ := flight_frame_defect_graph G
  let C := (1+B.bound*K)*M
  have hB := zero_le_one.trans B.bound_ge_one
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg hB (zero_le_one.trans hK))) hM
  refine ⟨min δ δ',lt_min hδ hδ',C,hC,?_⟩
  intro y v W hy hs hSmall hv hW a L hL H aux free
  let A := vectorField (G.linearization y v)
  let R := W - A
  have hA : SmoothEnergy A := tangent_vectorField_smooth (G.linearization_smoothEnergy hy hs hv)
  have hR : SmoothEnergy R := fun m => x_sub (hW m) (hA m)
  have hV := tangent_vectorField_smooth hR
  have hTest :
      2 * (pairAmp W R).re + fderiv ℝ (fderiv ℝ B.e) (coordinates 2 y)
        (coordinates 2 v) (coordinates 2 (vectorField R)) = 2 * (normAmp R)^2 := by
    rw [G.hessian_eq hy (hv 2) (hV 2), vectorField_pair_skew]
    change 2 * (pairAmp W R).re + 2 * -(pairAmp R A).re = _
    have hAmp := X_zero_iff.mp (hR 0)
    have hEq : (pairAmp W R).re - (pairAmp A R).re = (normAmp R)^2 := by
      rw [← Complex.sub_re, ← pair_sub_left (X_zero_iff.mp (hW 0)) (X_zero_iff.mp (hA 0)) hAmp,
        pair_norm_sq hAmp, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [pair_re_swap R A, ← hEq]
    ring
  have hy' : inBall B.radius y := ⟨hy.1,hy.2.trans_le G.subset⟩
  have hSmall' := (lower_X (by decide : 2 ≤ 4) (hs 4)).2.trans (le_min_iff.mp hSmall).1
  have hTestLoad := load hy' hs hSmall' hV
  have hKN := mul_nonneg (zero_le_one.trans hK) (xNorm_nonneg 2 (vectorField R))
  have hSub := flight_frame_aux B hy' hs hv hV a 0 hL hKN aux hTestLoad
  have hVBound := graph hy hs (le_min_iff.mp hSmall).2 hv hW
  have hSum := add_le_add (le_trans (le_abs_self _) (free R hR))
    (le_trans (le_abs_self _) hSub)
  have hFactor : 0 ≤ (1+B.bound*K)*L :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hB (zero_le_one.trans hK))) hL
  calc
    (normAmp R)^2 ≤ 2 * (normAmp R)^2 := by linarith [sq_nonneg (normAmp R)]
    _ ≤ (1+B.bound*K)*L * (xNorm 2 (vectorField R) + xNorm 3 R) := by
      rw [← hTest]
      dsimp only [H] at hSum
      have hExtra : 0 ≤ B.bound * K * L * xNorm 3 R :=
        mul_nonneg (mul_nonneg (mul_nonneg hB (zero_le_one.trans hK)) hL) (xNorm_nonneg _ _)
      linarith only [hSum,hExtra]
    _ ≤ (1+B.bound*K)*L * (M*(xNorm 4 W+xNorm 4 v)) := mul_le_mul_of_nonneg_left hVBound hFactor
    _ = C * L * (xNorm 4 W+xNorm 4 v) := by dsimp only [C]; ring

end QG.Scalar.Fields
