import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation
import QG.Scalar.Measurements.Stations.Variation.StationChangeRotation

/-! The real azimuthal generator on each fixed harmonic degree. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private rotationDeriv rotationDeriv_smooth rotationDeriv_adjoint
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private stationChange_rotation_harmonic
  from QG.Scalar.Measurements.Stations.Variation.StationChangeRotation
open private angularOptical_span angularPairing_eq from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerAngularRotation

set_option autoImplicit false

def stationAzimuthGenerator (H : Harmonics) (l : ℕ) :
    Matrix (Fin (2*l+1)) (Fin (2*l+1)) ℝ :=
  Matrix.of fun i j => ∫ n : Angle, rotationDeriv 0 1 (H.Y l i) n.val * H.Y l j n.val ∂solid

/-- The literal solid-angle coefficients give the exact real action on
the degree, with transpose equal to the negative generator. -/
theorem stationAzimuth_generator (H : Harmonics) (l : ℕ) :
    let M := stationAzimuthGenerator H l
    Mᵀ = -M ∧ ∀ i x, rotationDeriv 0 1 (H.Y l i) x = ∑ j, M i j * H.Y l j x := by
  intro M
  constructor
  · apply Matrix.ext
    intro i j
    change (∫ n : Angle, rotationDeriv 0 1 (H.Y l j) n.val * H.Y l i n.val ∂solid) =
      -(∫ n : Angle, rotationDeriv 0 1 (H.Y l i) n.val * H.Y l j n.val ∂solid)
    simpa only [mul_comm (H.Y l i _)] using
      rotationDeriv_adjoint (H.smooth l i 1) (H.smooth l j 1) 0 1
  · intro i x
    let f : Function3 := -rotationDeriv 0 1 (H.Y l i)
    have hSmooth : ContDiff ℝ 2 f :=
      (rotationDeriv_smooth (m := 2) (H.smooth l i 3) 0 1).neg
    have hHarmonic : grad2 f = 0 :=
      stationChange_rotation_harmonic (H.smooth l i 3) (H.harmonic l i) 0 1
    have hHomogeneous (s : ℝ) (y : Space3) : f (s • y) = s^l * f y := by
      dsimp only [f]
      cases l with
      | zero =>
        have hConst : H.Y 0 i = fun _ => H.Y 0 i 0 := by
          funext z
          simpa only [zero_smul, pow_zero, one_mul] using (H.homogeneous 0 i 0 z).symm
        have hPartial (k : Axis) (z : Space3) : partialD (H.Y 0 i) k z = 0 := by
          rw [hConst]
          simp only [partialD, fderiv_const_apply, _root_.zero_apply]
        simp only [Pi.neg_apply, rotationDeriv, hPartial, mul_zero, sub_self, neg_zero]
      | succ l =>
        have hPart (j : Axis) :=
          partialD_homogeneous (l := l) (H.smooth (l+1) i 1)
            (H.homogeneous (l+1) i) j s y
        simp only [Pi.neg_apply, rotationDeriv, PiLp.smul_apply, smul_eq_mul, hPart, pow_succ]
        ring
    obtain ⟨v,hv⟩ := angularOptical_span H hSmooth hHarmonic hHomogeneous
    have hEntry (j : Fin (2*l+1)) : M i j = -v j := by
      have hp := angularPairing_eq H hv j
      change (∫ n : Angle, (-rotationDeriv 0 1 (H.Y l i) n.val) * H.Y l j n.val ∂solid) =
        v j at hp
      simp only [neg_mul, integral_neg] at hp
      change (∫ n : Angle, rotationDeriv 0 1 (H.Y l i) n.val * H.Y l j n.val ∂solid) = _
      exact neg_eq_iff_eq_neg.mp hp
    calc
      _ = -f x := (neg_neg _).symm
      _ = -(∑ j, v j * H.Y l j x) := congrArg Neg.neg (hv x)
      _ = _ := by simp only [hEntry, neg_mul, Finset.sum_neg_distrib]

end QG.Scalar.Measurements.Stations
