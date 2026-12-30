import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.Stations.Cells.StationColumnResidual
import QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-! The pointwise energy bound for the corrected polar skew current. -/

noncomputable section

open Matrix QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private skewDot hasDerivAt_dot from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen
open private column_mulVec_sq from QG.Scalar.Measurements.Stations.Cells.StationColumnResidual

set_option autoImplicit false

theorem stationWardSkewPoint {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι]
    {W : ℝ × ℝ → ℝ} {A : Matrix ι ι ℝ} {T Y : ℝ × ℝ → ι → ℝ} {p : ℝ × ℝ},
    1 ≤ W p → ‖A‖ ≤ M → ContDiffAt ℝ 1 T p → ContDiffAt ℝ 1 Y p →
    let dt := fun f : ℝ × ℝ → ι → ℝ => fderiv ℝ f p (1,0)
    let dx := fun f : ℝ × ℝ → ι → ℝ => fderiv ℝ f p (0,1)
    let E := (facePolarCurrent A (T p) (dt T) (dx T) (Y p) (dt Y) (dx Y)).1
    let G := fun z => T z ⬝ᵥ Y z
    (E - angularSliceDeriv G p)^2 + (G p)^2 ≤
      C * (∑ i, stationWaveDensity W (fun z => T z i) p) * ∑ i, (Y p i)^2 := by
  let C := 8 * (1 + M^2) + 1
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith only [sq_nonneg M]
  refine ⟨C, hC, ?_⟩
  intro ι _ W A T Y p hW hA hT hY dt dx E G
  have hAngular {F : ℝ × ℝ → ι → ℝ} (hF : ContDiffAt ℝ 1 F p) (i : ι) :
      angularSliceDeriv (fun q => F q i) p = dt F i := by
    rw [angularSliceDeriv_eq ((contDiffAt_pi.mp hF i).differentiableAt_one),
      fderiv_apply hF.differentiableAt_one i]
    rfl
  have hSlice {F : ℝ × ℝ → ι → ℝ} (hF : ContDiffAt ℝ 1 F p) (i : ι) :
      HasDerivAt (fun t => F (t,p.2) i) (dt F i) p.1 := by
    rw [← hAngular hF i]
    exact seedUpper_sliceU ((contDiffAt_pi.mp hF i).differentiableAt_one)
  have hG : angularSliceDeriv G p = dt T ⬝ᵥ Y p + T p ⬝ᵥ dt Y :=
    (hasDerivAt_dot (hSlice hT) (hSlice hY)).deriv
  have hCorrected :
      E - angularSliceDeriv G p = -2 * (dt T ⬝ᵥ Y p + T p ⬝ᵥ (A *ᵥ Y p)) := by
    simp only [hG, E, facePolarCurrent, skewDot]
    ring
  let e := ∑ i, stationWaveDensity W (fun z => T z i) p
  let y := ∑ i, (Y p i)^2
  have hy : 0 ≤ y := Finset.sum_nonneg fun i _ => sq_nonneg (Y p i)
  have hEnergy (i : ι) : (dt T i)^2 + (T p i)^2 ≤
      stationWaveDensity W (fun z => T z i) p := by
    rw [stationWaveDensity, hAngular hT i]
    nlinarith only [sq_nonneg (radialSliceDeriv (fun z => T z i) p),
      mul_le_mul_of_nonneg_right hW (sq_nonneg (T p i))]
  have hTime : (∑ i, (dt T i)^2) ≤ e :=
    Finset.sum_le_sum fun i _ => (le_add_of_nonneg_right (sq_nonneg (T p i))).trans (hEnergy i)
  have hMass : (∑ i, (T p i)^2) ≤ e :=
    Finset.sum_le_sum fun i _ => (le_add_of_nonneg_left (sq_nonneg (dt T i))).trans (hEnergy i)
  have he : 0 ≤ e := (Finset.sum_nonneg fun i _ => sq_nonneg (T p i)).trans hMass
  have hDot (u v : ι → ℝ) :
      (u ⬝ᵥ v)^2 ≤ (∑ i, (u i)^2) * ∑ i, (v i)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hTimeDot : (dt T ⬝ᵥ Y p)^2 ≤ e * y :=
    (hDot (dt T) (Y p)).trans (mul_le_mul_of_nonneg_right hTime hy)
  have hMatrix : (∑ i, ((A *ᵥ Y p) i)^2) ≤ M^2 * y :=
    (column_mulVec_sq A (Y p)).trans
      (mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hM)).mpr hA) hy)
  have hMatrixDot : (T p ⬝ᵥ (A *ᵥ Y p))^2 ≤ e * (M^2 * y) :=
    (hDot (T p) (A *ᵥ Y p)).trans (mul_le_mul hMass hMatrix
      (Finset.sum_nonneg fun i _ => sq_nonneg ((A *ᵥ Y p) i)) he)
  have hGDot : (G p)^2 ≤ e * y :=
    (hDot (T p) (Y p)).trans (mul_le_mul_of_nonneg_right hMass hy)
  have hDifference : (E - angularSliceDeriv G p)^2 ≤
      8 * (dt T ⬝ᵥ Y p)^2 + 8 * (T p ⬝ᵥ (A *ᵥ Y p))^2 := by
    rw [hCorrected]
    nlinarith only [sq_nonneg (dt T ⬝ᵥ Y p - T p ⬝ᵥ (A *ᵥ Y p))]
  change (E - angularSliceDeriv G p)^2 + (G p)^2 ≤ C * e * y
  calc
    _ ≤ (8 * (dt T ⬝ᵥ Y p)^2 + 8 * (T p ⬝ᵥ (A *ᵥ Y p))^2) + e * y :=
      add_le_add hDifference hGDot
    _ ≤ (8 * (e * y) + 8 * (e * (M^2 * y))) + e * y :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hTimeDot (by norm_num : 0 ≤ (8 : ℝ)))
        (mul_le_mul_of_nonneg_left hMatrixDot (by norm_num : 0 ≤ (8 : ℝ)))) le_rfl
    _ = C * e * y := by
      dsimp [C]
      ring

end QG.Scalar.Measurements.Stations
