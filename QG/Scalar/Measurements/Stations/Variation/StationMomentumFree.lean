import QG.Scalar.Measurements.Stations.Variation.StationMomentumFreeTest
import QG.Scalar.Measurements.Stations.Variation.StationChangePosition
import QG.Canonical.EnergyLabels
import QG.Scalar.Fields.Peierls.WaitMomentumFourier

/-! The free velocity pairing in the ordinary amplitude norm. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal LineDeriv SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Scalar.Fields
open private ordinaryComponent_bound positionSpectrum positionSpectrum_norm_le from QG.Scalar.Measurements.Stations.Variation.StationChangePosition
open private energyData_apply_ne realMate_energyData_ne sqrt_two_sq
  from QG.Canonical.EnergyLabels
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private angularFourierL2_spatial_product from QG.Scalar.Fields.Peierls.WaitBoundaryFourier

set_option autoImplicit false

private theorem stationMomentumFree_velocity (c : Constants) (w : Label) (j : Component) :
    velocity (energyData c w) j = ⇑(sliceComponent j w.2) := by
  have h := QG.Canonical.Energy.data_energyData c w
  rcases j with ⟨i,j⟩ | ⟨⟩
  · exact congrArg (fun d : QG.Geometry.Fields => d.p i j) h
  · exact congrArg QG.Geometry.Fields.pi h

private theorem stationMomentumFree_sqrt_le (k : Space3) :
    Real.sqrt ‖k‖ ≤ Real.sqrt (1 + ‖k‖^2) := by
  apply Real.sqrt_le_sqrt
  nlinarith only [sq_nonneg (‖k‖ - 1)]

private theorem stationMomentumFree_spectrum (c : Constants) (w : Label) (j : Component)
    {k : Space3} (hk : k ≠ 0) :
    ‖transformSchwartz (sliceComponent j w.2) k‖ ≤
      Real.sqrt c.hbar * (Real.sqrt (1 + ‖k‖^2) *
        (‖amplitude c.hbar w k j‖ + ‖amplitude c.hbar w (-k) j‖)) := by
  let P := fourierSlice w.2 k j
  have he : P = (-Complex.I / Real.sqrt 2) *
      (energyData c w k j - realMate (energyData c w) k j) := by
    rw [energyData_apply_ne c w hk, realMate_energyData_ne c w hk,
      ← sub_div, ← mul_div_assoc, div_mul_eq_mul_div, div_div, ← pow_two, sqrt_two_sq]
    apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
    change P * 2 = -Complex.I *
      ((‖k‖ * fourierSlice w.1 k j + Complex.I * P) -
        (‖k‖ * fourierSlice w.1 k j - Complex.I * P))
    linear_combination (2 * P) * Complex.I_sq
  have hcoef : ‖(-Complex.I / Real.sqrt 2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [one_div] using
      (inv_le_one_of_one_le₀ (by norm_num : (1:ℝ) ≤ Real.sqrt 2))
  rw [← fourierSlice_component, ← show P = fourierSlice w.2 k j from rfl, he, norm_mul]
  calc
    _ ≤ ‖energyData c w k j‖ + ‖realMate (energyData c w) k j‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans (norm_sub_le _ _)
    _ = Real.sqrt c.hbar * (Real.sqrt ‖k‖ *
        (‖amplitude c.hbar w k j‖ + ‖amplitude c.hbar w (-k) j‖)) := by
      rw [realMate, Complex.norm_conj]
      simp only [energyData, toEnergy, weightedAmp, Pi.smul_apply, norm_smul, norm_neg, ← mul_add]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stationMomentumFree_sqrt_le k)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) (Real.sqrt_nonneg _)

private theorem stationMomentumFree_scalarSpectrum (c : Constants) (w : Label) (i : Axis)
    {k : Space3} (hk : k ≠ 0) :
    ‖transformSchwartz (∂_{axis i} (sliceComponent sc w.1)) k‖ ≤
      Real.sqrt c.hbar * (Real.sqrt (1 + ‖k‖^2) *
        (‖amplitude c.hbar w k sc‖ + ‖amplitude c.hbar w (-k) sc‖)) := by
  have hNorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNorm.ne'
  have he : transformSchwartz (sliceComponent sc w.1) k = positionSpectrum (energyData c w) sc k := by
    rw [← fourierSlice_component, positionSpectrum, energyData_apply_ne c w hk,
      realMate_energyData_ne c w hk, ← add_div, div_div, Complex.ofReal_mul, ← mul_assoc,
      ← pow_two, sqrt_two_sq]
    field_simp [hK]
    ring
  have hCancel : ‖k‖ * (Real.sqrt ‖k‖)⁻¹ = Real.sqrt ‖k‖ := by
    calc
      _ = (Real.sqrt ‖k‖ * Real.sqrt ‖k‖) * (Real.sqrt ‖k‖)⁻¹ := by
        rw [← pow_two, Real.sq_sqrt hNorm.le]
      _ = _ := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hNorm).ne', mul_one]
  let G := ‖amplitude c.hbar w k sc‖ + ‖amplitude c.hbar w (-k) sc‖
  rw [transformSchwartz_lineDeriv, he, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real]
  calc
    _ ≤ ‖k‖ * (Real.sqrt c.hbar * ((Real.sqrt ‖k‖)⁻¹ * G)) :=
      mul_le_mul (PiLp.norm_apply_le k i) (positionSpectrum_norm_le c w sc k)
        (norm_nonneg _) (norm_nonneg _)
    _ = Real.sqrt c.hbar * (Real.sqrt ‖k‖ * G) := by
      rw [show ‖k‖ * (Real.sqrt c.hbar * ((Real.sqrt ‖k‖)⁻¹ * G)) =
        Real.sqrt c.hbar * ((‖k‖ * (Real.sqrt ‖k‖)⁻¹) * G) by ring, hCancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stationMomentumFree_sqrt_le k) (by dsimp [G]; positivity))
      (Real.sqrt_nonneg _)

private theorem stationMomentumFree_pair (c : Constants) (w : Label) (j : Component)
    (p : Test) {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hSpectrum : ∀ k : Space3, k ≠ 0 →
      ‖transformSchwartz p k‖ ≤ Real.sqrt c.hbar * (Real.sqrt (1 + ‖k‖^2) *
        (‖amplitude c.hbar w k j‖ + ‖amplitude c.hbar w (-k) j‖))) :
    |∫ x : Space3, p x * f x| ≤
      (2 * Real.sqrt c.hbar) * normAmp (amplitude c.hbar w) *
        Real.sqrt (∫ x : Space3, (f x)^2 + ∑ k : Axis, (partialD f k x)^2) := by
  let C := Real.sqrt c.hbar
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let P := angularFourierL2 (p.toLp 2 volume)
  let a := amplitude c.hbar w
  let G (k : Space3) := ‖a k j‖ + ‖a (-k) j‖
  have hG₀ (k : Space3) : 0 ≤ G k := by dsimp [G]; positivity
  obtain ⟨hG, hGSq⟩ := ordinaryComponent_bound (amplitude_valid c.quantum w) j
  change MemLp G 2 volume at hG
  change (∫ k, G k^2) ≤ 4 * normAmp a^2 at hGSq
  obtain ⟨hf₂, hB, hBSq⟩ := stationMomentumFree_test hf hs
  let F := angularFourierL2 (hf₂.toLp f)
  let B (k : Space3) := Real.sqrt (1 + ‖k‖^2) * ‖F k‖
  have hB₀ (k : Space3) : 0 ≤ B k := by dsimp [B]; positivity
  change MemLp B 2 volume at hB
  change (∫ k, B k^2) = _ at hBSq
  let K (k : Space3) : ℂ := conj (P k) * F k
  have hK : Integrable K := (Lp.memLp P).star.integrable_mul (Lp.memLp F)
  have hPair : (∫ x, p x * f x) = (∫ k, K k).re :=
    angularFourierL2_spatial_product (p.memLp 2 volume) hf₂
  have hDom : ∀ᵐ k : Space3 ∂volume, ‖K k‖ ≤ C * (G k * B k) := by
    filter_upwards [angularFourierL2_schwartz p, Measure.ae_ne (volume : Measure Space3) 0]
      with k hP hk
    have hPot := hSpectrum k hk
    change ‖conj (P k) * F k‖ ≤ _
    rw [norm_mul, Complex.norm_conj, show P k = _ from hP]
    refine (mul_le_mul_of_nonneg_right hPot (norm_nonneg _)).trans_eq ?_
    dsimp [G, a, C, B]
    ring
  have hCS : (∫ k, G k * B k) ≤ Real.sqrt (∫ k, G k^2) * Real.sqrt (∫ k, B k^2) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall hG₀) (Eventually.of_forall hB₀)
      (by simpa only [ENNReal.ofReal_ofNat] using hG)
      (by simpa only [ENNReal.ofReal_ofNat] using hB)
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h
  have hRoot : Real.sqrt (∫ k, G k^2) ≤ 2 * normAmp a := by
    refine (Real.sqrt_le_sqrt hGSq).trans_eq ?_
    rw [show 4 * normAmp a^2 = (2 * normAmp a)^2 by ring,
      Real.sqrt_sq (show 0 ≤ (2:ℝ) * normAmp a from
        mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  rw [hPair]
  calc
    _ ≤ ‖∫ k, K k‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ k, ‖K k‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ k, C * (G k * B k) :=
      integral_mono_ae hK.norm ((hG.integrable_mul hB).const_mul C) hDom
    _ ≤ C * ((2 * normAmp a) * Real.sqrt (∫ k, B k^2)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (hCS.trans (mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg _))) hC
    _ = _ := by rw [hBSq]; dsimp [a]; ring


/-- The free velocity acts uniformly on compact C¹ tests equipped with their
inhomogeneous first-order spatial Lebesgue norm. -/
theorem stationMomentum_free (c : Constants) :
    ∃ L > (0:ℝ), ∀ (w : Label) (j : Component) (f : Space3 → ℝ),
      ContDiff ℝ 1 f → HasCompactSupport f →
      |∫ x : Space3, velocity (energyData c w) j x * f x| ≤
        L * normAmp (amplitude c.hbar w) *
          Real.sqrt (∫ x : Space3, (f x)^2 + ∑ k : Axis, (partialD f k x)^2) := by
  refine ⟨2 * Real.sqrt c.hbar, mul_pos (by norm_num) (Real.sqrt_pos.mpr c.quantum), ?_⟩
  intro w j f hf hs
  rw [stationMomentumFree_velocity]
  exact stationMomentumFree_pair c w j _ hf hs (fun _ => stationMomentumFree_spectrum c w j)

/-- The scalar configuration's spatial gradient satisfies the same free
pairing bound against compact C¹ tests. -/
theorem stationMomentum_freeScalar (c : Constants) :
    ∃ L > (0:ℝ), ∀ (w : Label) (i : Axis) (f : Space3 → ℝ),
      ContDiff ℝ 1 f → HasCompactSupport f →
      |∫ x : Space3, partialD (position (energyData c w) sc) i x * f x| ≤
        L * normAmp (amplitude c.hbar w) *
          Real.sqrt (∫ x : Space3, (f x)^2 + ∑ k : Axis, (partialD f k x)^2) := by
  refine ⟨2 * Real.sqrt c.hbar, mul_pos (by norm_num) (Real.sqrt_pos.mpr c.quantum), ?_⟩
  intro w i f hf hs
  let q := sliceComponent sc w.1
  let p : Test := ∂_{axis i} q
  have hq : position (energyData c w) sc = ⇑q :=
    congrArg QG.Geometry.Fields.phi (QG.Canonical.Energy.data_energyData c w)
  have he : partialD (position (energyData c w) sc) i = ⇑p := by
    rw [hq]
    funext x
    exact (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _).symm
  rw [he]
  exact stationMomentumFree_pair c w sc p hf hs (fun _ => stationMomentumFree_scalarSpectrum c w i)

end QG.Scalar.Measurements.Stations
