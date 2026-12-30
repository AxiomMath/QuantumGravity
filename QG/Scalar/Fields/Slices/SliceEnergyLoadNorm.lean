import QG.Scalar.Fields.Slices.PhysicalSliceDual
import QG.Scalar.Geometry.Dirichlet.StrongBounds
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Passing from strong energy-slope loads to the ordinary physical
amplitude norm is bounded and linear at the level of amplitude classes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem sliceEnergy_pair (c : Constants) (z : Label) (a : Amp) :
    pairAmp (energyData c z) a = pairAmp (amplitude c.hbar z) (toEnergy c a) := by
  unfold pairAmp
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro i _
  simp only [energyData, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  ring

private theorem loadAmplitude_sub_ae (a b : Phase →L[ℝ] ℝ) :
    loadAmplitude (a - b) =ᵐ[volume] loadAmplitude a - loadAmplitude b := by
  apply Canonical.SmallBranch.ae_eq_of_coordinates_eq (loadAmplitude_X _) (x_sub
    (loadAmplitude_X _) (loadAmplitude_X _))
  rw [coordinates_sub (loadAmplitude_X _) (loadAmplitude_X _), coordinates_loadAmplitude,
    coordinates_loadAmplitude, coordinates_loadAmplitude, map_sub]

private theorem loadAmplitude_pair_sub (c : Constants) (z : Label) (a b : Phase →L[ℝ] ℝ) :
    pairAmp (energyData c z) (loadAmplitude (a - b)) =
      pairAmp (energyData c z) (loadAmplitude a) - pairAmp (energyData c z) (loadAmplitude b) := by
  let f := energyData c z
  have hf := (amplitude_norm_of_X (Canonical.CarrierLabels.smoothLabels c z 2)).1
  have ha := (amplitude_norm_of_X (loadAmplitude_X a)).1
  have hb := (amplitude_norm_of_X (loadAmplitude_X b)).1
  have he := ampLp_congr (amplitude_norm_of_X (loadAmplitude_X (a - b))).1
    (amplitude_sub ha hb) (loadAmplitude_sub_ae a b)
  rw [← ampLp_inner hf (amplitude_norm_of_X (loadAmplitude_X (a - b))).1, he,
    ampLp_sub ha hb, inner_sub_right, ampLp_inner hf ha, ampLp_inner hf hb]

/-- A difference of mixed energy loads in the strong dual norm bounds the
difference of their evaluations on physical labels in the ordinary norm. -/
theorem sliceMixedLoad_norm_difference (c : Constants) (a b : Phase →L[ℝ] ℝ) (z : Label) :
    |2 * (pairAmp (energyData c z) (loadAmplitude a)).re -
      2 * (pairAmp (energyData c z) (loadAmplitude b)).re| ≤
      (2 * (Real.sqrt c.hbar * (Real.sqrt (Fintype.card Component) * ‖physicalRiesz‖)) *
        ‖a - b‖) * normAmp (amplitude c.hbar z) := by
  have he : 2 * (pairAmp (energyData c z) (loadAmplitude a)).re -
      2 * (pairAmp (energyData c z) (loadAmplitude b)).re =
      2 * (pairAmp (energyData c z) (loadAmplitude (a - b))).re := by
    rw [loadAmplitude_pair_sub, Complex.sub_re, mul_sub]
  have hd := (toEnergy_X_two c (loadAmplitude_X (a - b)))
  have hc : xNorm 2 (loadAmplitude (a - b)) ≤
      Real.sqrt (Fintype.card Component) * (‖physicalRiesz‖ * ‖a - b‖) := by
    refine (xNorm_le_coordinates (loadAmplitude_X (a - b))).trans ?_
    rw [coordinates_loadAmplitude]
    exact mul_le_mul_of_nonneg_left (physicalRiesz.le_opNorm _) (Real.sqrt_nonneg _)
  have hz : 0 ≤ normAmp (amplitude c.hbar z) := by
    rw [← ampLp_norm (amplitude_valid c.quantum z)]
    positivity
  rw [he, sliceEnergy_pair, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖pairAmp (amplitude c.hbar z) (toEnergy c (loadAmplitude (a - b)))‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (normAmp (amplitude c.hbar z) * normAmp (toEnergy c (loadAmplitude (a - b)))) :=
      mul_le_mul_of_nonneg_left (pair_bound (amplitude_valid c.quantum z) hd.1) (by norm_num)
    _ ≤ 2 * (normAmp (amplitude c.hbar z) * (Real.sqrt c.hbar * xNorm 2 (loadAmplitude (a - b)))) := by
      gcongr
      exact hd.2
    _ ≤ 2 * (normAmp (amplitude c.hbar z) * (Real.sqrt c.hbar *
        (Real.sqrt (Fintype.card Component) * (‖physicalRiesz‖ * ‖a - b‖)))) := by
      gcongr
    _ = _ := by ring

end QG.Scalar.Fields
