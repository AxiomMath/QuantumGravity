import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured
import QG.Boson.LegActions

/-! Exact shell rescaling and the sum with the two ordinary exterior profiles. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson
open private angularDensityEnergy from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured

/-- The shell amplitude is (s^{-1/2} D_{1/s} y) in the energy coordinates. -/
def trialOrderedShellAmplitude (s : ℝ) (y : Amp) : Amp :=
  (((Real.sqrt s)⁻¹ : ℝ) : ℂ) • dilate s⁻¹ y

theorem trialOrderedShellAmplitude_valid {s : ℝ} (hs : 0 < s) {y : Amp}
    (hy : Amplitude y) : Amplitude (trialOrderedShellAmplitude s y) :=
  amplitude_smul _ (dilate_valid (inv_pos.mpr hs) hy)

private theorem trialOrderedSq_smul (r : ℝ) (y : Amp) (k : Space3) :
    ScalarModel.sq ((r : ℂ) • y) k = r ^ 2 * ScalarModel.sq y k := by
  simp only [ScalarModel.sq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private theorem trialOrderedSq_dilate {L : ℝ} (hL : 0 < L) (y : Amp) (k : Space3) :
    ScalarModel.sq (dilate L y) k = L ^ 3 * ScalarModel.sq y (L • k) := by
  have hcoef : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
    rw [pow_two, ← Real.rpow_add hL, show (3 / 2 : ℝ) + 3 / 2 = 3 by norm_num]
    exact Real.rpow_natCast L 3
  simp only [ScalarModel.sq, dilate, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg hL.le _), mul_pow, hcoef, Finset.mul_sum]

private theorem trialOrderedFlux_smul (r : ℝ) (y : Amp) :
    flux ((r : ℂ) • y) = r ^ 2 • flux y := by
  have he : (fun k : Space3 => (ScalarModel.sq ((r : ℂ) • y) k / ‖k‖) • k) =
      fun k => r ^ 2 • ((ScalarModel.sq y k / ‖k‖) • k) := by
    funext k
    rw [trialOrderedSq_smul, smul_smul, mul_div_assoc]
  rw [flux, he, integral_smul]
  rfl

private theorem trialOrderedFlux_dilate {L : ℝ} (hL : 0 < L) (y : Amp) :
    flux (dilate L y) = flux y := by
  let f (k : Space3) := (ScalarModel.sq y k / ‖k‖) • k
  have he : (fun k : Space3 => (ScalarModel.sq (dilate L y) k / ‖k‖) • k) =
      fun k => L ^ 3 • f (L • k) := by
    funext k
    rw [trialOrderedSq_dilate hL]
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg hL.le, smul_smul, smul_smul]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = L ^ 3 * (ScalarModel.sq y (L • k) * ‖k‖⁻¹) := mul_assoc _ _ _
      _ = L ^ 3 * (ScalarModel.sq y (L • k) * (‖k‖⁻¹ * (L⁻¹ * L))) := by
        rw [inv_mul_cancel₀ hL.ne', mul_one]
      _ = _ := by ring
  rw [flux, he, integral_smul, Measure.integral_comp_smul_of_nonneg volume f L (hR := hL.le),
    finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hL.ne'), one_smul]
  rfl

/-- Both energy and cone defect scale with the inverse shell size. -/
theorem trialOrderedShellAmplitude_scaling {s : ℝ} (hs : 0 < s) {y : Amp}
    (hy : Amplitude y) :
    s * normAmp (trialOrderedShellAmplitude s y) ^ 2 = normAmp y ^ 2 ∧
    s * trialOrderedPhysicalDefect (trialOrderedShellAmplitude s y) = trialOrderedPhysicalDefect y := by
  have hcoef : (Real.sqrt s)⁻¹ ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have hdil : Amplitude (dilate s⁻¹ y) := dilate_valid (inv_pos.mpr hs) hy
  have he : normAmp (trialOrderedShellAmplitude s y) ^ 2 = s⁻¹ * normAmp y ^ 2 := by
    rw [← trialOrderedDensityEnergy_eq (trialOrderedShellAmplitude_valid hs hy)]
    unfold angularDensityEnergy
    simp_rw [trialOrderedShellAmplitude, trialOrderedSq_smul, hcoef]
    rw [integral_const_mul]
    change _ * angularDensityEnergy (ScalarModel.sq (dilate s⁻¹ y)) = _
    rw [trialOrderedDensityEnergy_eq hdil]
    simp only [normAmp, dilate_pair (inv_pos.mpr hs)]
  have hFlux : flux (trialOrderedShellAmplitude s y) = s⁻¹ • flux y := by
    rw [trialOrderedShellAmplitude, trialOrderedFlux_smul, hcoef, trialOrderedFlux_dilate (inv_pos.mpr hs)]
  rw [he, trialOrderedPhysicalDefect, he, hFlux, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← mul_sub, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul, one_mul]
  exact ⟨rfl, rfl⟩

/-- The finite minimum includes one, so the empty active shell family has
the same definition. -/
def trialOrderedMarginFloor {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (γ : ι → ℝ) : ℝ :=
  (insert 1 (I.image γ)).min' ⟨1, Finset.mem_insert_self _ _⟩

theorem trialOrderedMarginFloor_pos {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (γ : ι → ℝ) (hγ : ∀ i ∈ I, 0 < γ i) :
    0 < trialOrderedMarginFloor I γ := by
  have hm : trialOrderedMarginFloor I γ ∈ insert 1 (I.image γ) := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with hm | hm
  · rw [hm]
    exact zero_lt_one
  · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
    rw [← he]
    exact hγ i hi

/-- Sum the ordered classical terms before the distinguished-leg terms.
The two ordinary factors are the same real shell profile. An additional
exterior contraction may be signed, since only its square enters. -/
theorem trialOrderedSoftSum_cone {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {y : Amp} (hy : Amplitude y) (s f Q γ P : ι → ℝ)
    (hs : ∀ i ∈ I, 0 < s i) (hQ : ∀ i ∈ I, |Q i| ≤ 1)
    (hγ : ∀ i ∈ I, γ i ∈ Icc (0 : ℝ) 1)
    (hpart : ∑ i ∈ I, (f i * normAmp (trialOrderedShellAmplitude (s i) y) ^ 2) ^ 2 ≤ 1)
    (hP : ∀ i ∈ I, let z := trialOrderedShellAmplitude (s i) y;
      -(1 - γ i / 2) * ((normAmp z ^ 2) ^ 2 * trialOrderedPhysicalDefect z) ≤ P i) :
    trialOrderedMarginFloor I γ / 2 * trialOrderedPhysicalDefect y ≤
    trialOrderedPhysicalDefect y + (∑ i ∈ I, s i * (f i * Q i) ^ 2 * P i) := by
  let m := trialOrderedMarginFloor I γ
  let δ := trialOrderedPhysicalDefect y
  let v (i : ι) := normAmp (trialOrderedShellAmplitude (s i) y) ^ 2
  let d (i : ι) := trialOrderedPhysicalDefect (trialOrderedShellAmplitude (s i) y)
  let w (i : ι) := (f i * v i) ^ 2
  have hδ : 0 ≤ δ :=
    (trialOrderedMeasured_bounds hy (Θ := fun _ => 1) measurable_const
      (fun _ => ⟨zero_le_one, le_rfl⟩)).2.1.1
  have hm₁ : m ≤ 1 := Finset.min'_le _ 1 (Finset.mem_insert_self _ _)
  have hmi (i : ι) (hi : i ∈ I) : m ≤ γ i :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem γ hi))
  have hFactor : 0 ≤ (1 - m / 2) * δ :=
    mul_nonneg (by linarith) hδ
  have hEach (i : ι) (hi : i ∈ I) :
      -((1 - m / 2) * δ) * w i ≤ s i * (f i * Q i) ^ 2 * P i := by
    have hsd : s i * d i = δ := (trialOrderedShellAmplitude_scaling (hs i hi) hy).2
    have hP' := mul_le_mul_of_nonneg_left (hP i hi)
      (mul_nonneg (hs i hi).le (sq_nonneg (f i * Q i)))
    have hQ₂ : Q i ^ 2 ≤ 1 := by
      rw [← sq_abs (Q i)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hQ i hi) 2).trans_eq (one_pow _)
    have hcoef : (1 - γ i / 2) * Q i ^ 2 ≤ 1 - m / 2 :=
      (mul_le_of_le_one_right (by linarith [(hγ i hi).2]) hQ₂).trans (by linarith [hmi i hi])
    have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hδ (sq_nonneg (f i * v i)))
    calc
      _ ≤ -((1 - γ i / 2) * Q i ^ 2) * δ * w i := by dsimp only [w]; nlinarith
      _ = s i * (f i * Q i) ^ 2 * (-(1 - γ i / 2) * (v i ^ 2 * d i)) := by
        rw [← hsd]
        dsimp only [w]
        ring
      _ ≤ _ := hP'
  have hWeighted := Finset.sum_le_sum hEach
  rw [← Finset.mul_sum] at hWeighted
  have hWeight : ∑ i ∈ I, w i ≤ 1 := hpart
  have hTotal := mul_le_mul_of_nonneg_left hWeight hFactor
  change m / 2 * δ ≤ δ + (∑ i ∈ I, s i * (f i * Q i) ^ 2 * P i)
  linarith

/-- The ordinary shell profile `χ(v/a)/v` with its zero extension. -/
def trialOrderedEnergyProfile (a : ℝ) (χ : ℝ → ℝ) (v : ℝ) : ℝ := χ (v / a) / v

/-- Apply the finite sum to the actual ordinary profiles. The squared partition
may be restricted to the active shells. -/
theorem trialOrderedSoftSum_profile_cone {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {y : Amp} (hy : Amplitude y) (a : ℝ) (χ : ℝ → ℝ) (s Q γ P : ι → ℝ)
    (hs : ∀ i ∈ I, 0 < s i) (hQ : ∀ i ∈ I, |Q i| ≤ 1)
    (hγ : ∀ i ∈ I, γ i ∈ Icc (0 : ℝ) 1)
    (hpart : ∑ i ∈ I, χ (normAmp y ^ 2 / (s i * a)) ^ 2 ≤ 1)
    (hP : ∀ i ∈ I, let z := trialOrderedShellAmplitude (s i) y;
      -(1 - γ i / 2) * ((normAmp z ^ 2) ^ 2 * trialOrderedPhysicalDefect z) ≤ P i) :
    let v (i : ι) := normAmp (trialOrderedShellAmplitude (s i) y) ^ 2
    trialOrderedMarginFloor I γ / 2 * trialOrderedPhysicalDefect y ≤
    trialOrderedPhysicalDefect y +
      (∑ i ∈ I, s i * (trialOrderedEnergyProfile a χ (v i) * Q i) ^ 2 * P i) := by
  let v (i : ι) := normAmp (trialOrderedShellAmplitude (s i) y) ^ 2
  refine trialOrderedSoftSum_cone I hy s (fun i => trialOrderedEnergyProfile a χ (v i)) Q γ P
    hs hQ hγ ?_ hP
  refine le_trans ?_ hpart
  apply Finset.sum_le_sum
  intro i hi
  change (trialOrderedEnergyProfile a χ (v i) * v i) ^ 2 ≤ _
  by_cases hz : v i = 0
  · rw [hz, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  have he : s i * v i = normAmp y ^ 2 := (trialOrderedShellAmplitude_scaling (hs i hi) hy).1
  rw [trialOrderedEnergyProfile, div_mul_cancel₀ _ hz, ← he, mul_div_mul_left _ _ (hs i hi).ne']

end QG.Scalar.Scattering
