import QG.Scalar.Measurements.Stations.Waves.StationWaveTest
import QG.Scalar.Measurements.Stations.Waves.StationWaveOffTime

/-! Identify both real quadratures of the signed list in the geometric frame. -/

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapValid)
open private faceOneBodyOfAmp_inner from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false

/-- The difference of the direct and reflected squared norms is the
symplectic pairing of the two physical quadratures with its CCR factor. -/
theorem stationWaveQuadratures {c : Constants} {a l : ℝ} (ha : a < l)
    (T : Tangent) (K : StationWaveColumns)
    (P : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (hTest : ∀ (w : Label) (i : ModeIndex × ℤ) (x : Lp ℂ 2 (volume : Measure ℝ)),
      (⟪stationWaveTest c T w,K i x⟫_ℂ).im +
        (⟪stationWaveTest c T w,K (i.1,-i.2) (stationWaveConj x)⟫_ℂ).im =
      (⟪stationWaveCoeff ha (P w) i,x⟫_ℂ).re)
    (S : Finset (ModeIndex × ℤ)) (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hRead : ∀ w : Label, let r := ∑ i ∈ S, ⟪stationWaveCoeff ha (P w) i,x i⟫_ℂ
      2 * (pairAmp (amplitude c.hbar w) f).im = r.re ∧
      2 * (pairAmp (amplitude c.hbar w) g).im = r.im) :
    ‖∑ i ∈ S, K i (x i)‖^2 - ‖∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (x i))‖^2 =
      -4 * (pairAmp f g).im := by
  let X := ∑ i ∈ S, K i (x i)
  let Y := ∑ i ∈ S, K (i.1,-i.2) (stationWaveConj (x i))
  let A := ((1/2 : ℝ) : ℂ) • (X+Y)
  let B := ((1/2 : ℝ) : ℂ) • (-Complex.I • (X-Y))
  let r (w : Label) := ∑ i ∈ S, ⟪stationWaveCoeff ha (P w) i,x i⟫_ℂ
  have hConjI (z : Lp ℂ 2 (volume : Measure ℝ)) :
      stationWaveConj (Complex.I • z) = -Complex.I • stationWaveConj z := by
    apply Lp.ext
    filter_upwards [stationWaveConj_apply (Complex.I • z), Lp.coeFn_smul Complex.I z,
      Lp.coeFn_smul (-Complex.I) (stationWaveConj z), stationWaveConj_apply z] with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃]
    change (starRingEnd ℂ) (Complex.I * z t) = -Complex.I * stationWaveConj z t
    rw [h₄, map_mul, Complex.conj_I]
  have hMinusI (z : ℂ) : (-Complex.I * z).im = -z.re := by simp [Complex.mul_im]
  have hHalf (z : ℂ) : 2 * (((1/2 : ℝ) : ℂ) * z).im = z.im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hRe (w : Label) : (⟪stationWaveTest c T w,X+Y⟫_ℂ).im = (r w).re := by
    simp only [X, Y, r, inner_add_right, inner_sum, Complex.add_im, Complex.im_sum,
      Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hTest w i (x i)
  have hIm (w : Label) : (⟪stationWaveTest c T w,-Complex.I • (X-Y)⟫_ℂ).im = (r w).im := by
    have hDiff : (⟪stationWaveTest c T w,X⟫_ℂ).re - (⟪stationWaveTest c T w,Y⟫_ℂ).re =
        -(r w).im := by
      simp only [X, Y, r, inner_sum, Complex.re_sum, Complex.im_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [hConjI, inner_smul_right, Complex.mul_im, Complex.mul_re, sub_eq_add_neg] using
        hTest w i (Complex.I • x i)
    rw [inner_smul_right (𝕜 := ℂ) (stationWaveTest c T w) (X-Y) (-Complex.I), hMinusI, inner_sub_right, Complex.sub_re, hDiff, neg_neg]
  have hA : A = QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct f) (mapValid T.continuous.1 hf) := by
    apply stationWaveTest_separates c T hf
    intro w
    dsimp only [A]
    rw [inner_smul_right (𝕜 := ℂ) (stationWaveTest c T w) (X+Y), hHalf, hRe]
    exact (hRead w).1.symm
  have hB : B = QG.Scalar.Laboratory.faceOneBodyOfAmp (T.direct g) (mapValid T.continuous.1 hg) := by
    apply stationWaveTest_separates c T hg
    intro w
    dsimp only [B]
    rw [inner_smul_right (𝕜 := ℂ) (stationWaveTest c T w) (-Complex.I • (X-Y)), hHalf, hIm]
    exact (hRead w).2.symm
  have hSymp : (⟪A,B⟫_ℂ).im = (pairAmp f g).im := by
    rw [hA, hB, faceOneBodyOfAmp_inner, T.symplectic _ _ hf hg]
  have hReCross : (⟪X+Y,X-Y⟫_ℂ).re = ‖X‖^2 - ‖Y‖^2 := by
    have hComm : (⟪Y,X⟫_ℂ).re = (⟪X,Y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) Y X
    have hSelf (z : QG.Scalar.Laboratory.FaceOneBody) : (⟪z,z⟫_ℂ).re = ‖z‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
    simp only [inner_add_left, inner_sub_right, Complex.add_re, Complex.sub_re, hSelf, hComm]
    ring
  change ‖X‖^2 - ‖Y‖^2 = -4 * (pairAmp f g).im
  rw [← hSymp]
  dsimp only [A, B]
  rw [inner_smul_left (𝕜 := ℂ) (X+Y), inner_smul_right (𝕜 := ℂ) (X+Y) (-Complex.I • (X-Y)),
    inner_smul_right (𝕜 := ℂ) (X+Y) (X-Y), Complex.conj_ofReal]
  have hScale (z : ℂ) : (((1/2 : ℝ) : ℂ) * (((1/2 : ℝ) : ℂ) * z)).im = z.im / 4 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hScale, hMinusI, hReCross]
  ring

end QG.Scalar.Measurements.Stations
