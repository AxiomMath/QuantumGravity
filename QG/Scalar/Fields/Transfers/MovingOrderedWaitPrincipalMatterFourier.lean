import QG.Scalar.Fields.Transfers.MovingOrderedWaitPrincipalMatter
import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Boson.PlaneSquare
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! The uncut matter coefficient on the low tensor leg, integrated in its
background Fourier variable. -/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Scattering
open private symbolPrefactor matterSymbol matterSymbol_apply matterCoefficient
  from QG.Boson.Symbol
open private positionWeightedMoments moment_zero position_weight_memLp momentumDecay momentumDecay_memLp
  from QG.Scalar.Geometry.Dirichlet.Fourier
open QG.Scalar.Geometry (positionFourierWeight)

/-- Cartesian contraction on the complex tensor Fourier leg. -/
def movingOrderedWaitMatterContraction (T : Matrix Axis Axis ℂ) (p q : Space3) : ℂ :=
  ∑ j, (∑ i, (p i : ℂ) * T i j) * (q j : ℂ)

/-- The low tensor and two high scalar momenta use the exact conserving
triad and the output radius of the second high leg. -/
def movingOrderedWaitLowTensorFourier (T : Matrix Axis Axis ℂ) (q ν : Space3) (m : ℝ) : ℂ :=
  let p := m • ν
  let z := -(q + p)
  (‖z‖ : ℂ) * movingOrderedWaitMatterContraction T p z /
    (2 * (‖q‖ + ‖p‖ + ‖z‖ : ℝ) * (‖q‖ * ‖p‖ * ‖z‖ : ℝ))

/-- The complex Fourier coefficient uses the original matter summand and
the original second high-leg output radius on the conserving triad. -/
theorem movingOrderedWait_lowTensorFourier_original (c : Constants)
    (T : Matrix Axis Axis ℂ) (q ν : Space3) (m : ℝ) (z : Fin 3 → Fibre)
    (hT : ∀ i j, z 0 (tt i j) = T i j) :
    let k : Shell 3 := ![q, m • ν, -(q + m • ν)]
    (‖k 2‖ : ℂ) * symbolPrefactor c *
      (((∑ i, ‖k i‖) / (∏ i, ‖k i‖) : ℝ) : ℂ) * matterSymbol k z =
        symbolPrefactor c * movingOrderedWaitLowTensorFourier T q ν m * z 1 sc * z 2 sc := by
  intro k
  let s := ∑ i, ‖k i‖
  let d := ∏ i, ‖k i‖
  have hForm : movingOrderedWaitLowTensorFourier T q ν m =
      (‖k 2‖ : ℂ) * movingOrderedWaitMatterContraction T (k 1) (k 2) /
        (2 * (s : ℂ) * (d : ℂ)) := by
    simp only [movingOrderedWaitLowTensorFourier, s, d, k, Fin.sum_univ_three,
      Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.ofReal_add, Complex.ofReal_mul]
    rfl
  rw [hForm]
  by_cases hd : d = 0
  · simp [d, hd]
  have hd₀ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <|
    (Finset.sum_pos (fun j _ => norm_pos_iff.mpr fun hj =>
      hd (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, norm_zero]))) Finset.univ_nonempty).ne'
  rw [matterSymbol_apply]
  simp only [matterCoefficient, hT, Complex.ofReal_div, Complex.ofReal_mul]
  change (‖k 2‖ : ℂ) * symbolPrefactor c * ((s : ℂ) / (d : ℂ)) *
    (1/2 * (∑ i, ∑ j, ((k 1 i : ℂ) / (s : ℂ)) * ((k 2 j : ℂ) / (s : ℂ)) *
       (T i j * z 1 sc * z 2 sc))) =
    symbolPrefactor c * ((‖k 2‖ : ℂ) * movingOrderedWaitMatterContraction T (k 1) (k 2) /
      (2 * (s : ℂ) * (d : ℂ))) * z 1 sc * z 2 sc
  have hRow :
      (∑ i, ∑ j, ((k 1 i : ℂ) / (s : ℂ)) * ((k 2 j : ℂ) / (s : ℂ)) *
        (T i j * z 1 sc * z 2 sc)) =
      movingOrderedWaitMatterContraction T (k 1) (k 2) / (s : ℂ)^2 * z 1 sc * z 2 sc := by
    simp only [movingOrderedWaitMatterContraction, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by field_simp [hs]
  rw [hRow]
  field_simp [hs, hd₀]


private theorem matterContraction_norm_le (T : Matrix Axis Axis ℂ) (ν : Space3) (hν : ‖ν‖ = 1) :
    ‖movingOrderedWaitMatterContraction T ν ν‖ ≤ ∑ i, ∑ j, ‖T i j‖ := by
  simp only [movingOrderedWaitMatterContraction, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  have hi := (PiLp.norm_apply_le ν i).trans_eq hν
  have hj := (PiLp.norm_apply_le ν j).trans_eq hν
  calc
    ‖ν i‖ * ‖T i j‖ * ‖ν j‖ ≤ ‖T i j‖ * ‖ν j‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hi) (norm_nonneg _)
    _ ≤ ‖T i j‖ := mul_le_of_le_one_right (norm_nonneg _) hj

private theorem matterFourier_coefficient_eq (T : Matrix Axis Axis ℂ) (q ν : Space3)
    (hν : ‖ν‖ = 1) {m : ℝ} (hm : 0 < m) (hq : q ≠ 0) (hz : q + m • ν ≠ 0)
    (hT : ∀ j, ∑ i, (q i : ℂ) * T i j = 0) (hSym : ∀ i j, T i j = T j i) :
    movingOrderedWaitLowTensorFourier T q ν m =
      (-movingOrderedWaitMatterContraction T ν ν / (2 * (‖q‖ : ℂ))) *
        ((m / (‖q‖ + m + ‖q + m • ν‖) : ℝ) : ℂ) := by
  let p := m • ν
  let z := -(q + p)
  let C := movingOrderedWaitMatterContraction T ν ν
  let t := ‖q‖ + m + ‖z‖
  have hp : ‖p‖ = m := by simp [p, norm_smul, abs_of_pos hm, hν]
  have ht : 0 < t := by dsimp only [t]; positivity
  have hq₀ := norm_pos_iff.mpr hq
  have hz₀ : 0 < ‖z‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hz)
  have hScale : movingOrderedWaitMatterContraction T p z = -(m : ℂ)^2 * C := by
    have hSwap : movingOrderedWaitMatterContraction T p z = movingOrderedWaitMatterContraction T z p := by
      simp only [movingOrderedWaitMatterContraction, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hSym i j]; ring
    have hTrans (j : Axis) : (∑ i, (z i : ℂ) * T i j) = -(∑ i, (p i : ℂ) * T i j) := by
      simp only [z, PiLp.neg_apply, PiLp.add_apply, Complex.ofReal_neg, Complex.ofReal_add, neg_mul,
        Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib, hT, zero_add]
    rw [hSwap]
    simp only [movingOrderedWaitMatterContraction, hTrans, neg_mul, ← Finset.sum_neg_distrib,
      p, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, C, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hEq : movingOrderedWaitLowTensorFourier T q ν m =
      (-C / (2 * (‖q‖ : ℂ))) * ((m / t : ℝ) : ℂ) := by
    change (‖z‖ : ℂ) * movingOrderedWaitMatterContraction T p z /
      (2 * (‖q‖ + ‖p‖ + ‖z‖ : ℝ) * (‖q‖ * ‖p‖ * ‖z‖ : ℝ)) = _
    rw [hScale, hp]
    push_cast
    have hT₀ := Complex.ofReal_ne_zero.mpr ht.ne'
    change _ = (-C / (2 * (‖q‖ : ℂ))) * ((m : ℂ) / (t : ℂ))
    rw [show (‖q‖ : ℂ) + (m : ℂ) + (‖z‖ : ℂ) = (t : ℂ) by
      change (‖q‖ : ℂ) + (m : ℂ) + (‖z‖ : ℂ) = ((‖q‖ + m + ‖z‖ : ℝ) : ℂ)
      simp only [Complex.ofReal_add]]
    field_simp [Complex.ofReal_ne_zero.mpr hz₀.ne', Complex.ofReal_ne_zero.mpr hq₀.ne',
      Complex.ofReal_ne_zero.mpr hm.ne', hT₀]
  simpa only [t, z, p, norm_neg] using hEq

private theorem matterFourier_coefficient_eq_all (T : Matrix Axis Axis ℂ) (q ν : Space3)
    (hν : ‖ν‖ = 1) {m : ℝ} (hm : 0 < m)
    (hT : ∀ j, ∑ i, (q i : ℂ) * T i j = 0) (hSym : ∀ i j, T i j = T j i) :
    movingOrderedWaitLowTensorFourier T q ν m =
      (-movingOrderedWaitMatterContraction T ν ν / (2 * (‖q‖ : ℂ))) *
        ((m / (‖q‖ + m + ‖q + m • ν‖) : ℝ) : ℂ) := by
  by_cases hq : q = 0
  · simp [hq, movingOrderedWaitLowTensorFourier]
  by_cases hz : q + m • ν = 0
  · have hqv : q = -(m • ν) := eq_neg_of_add_eq_zero_left hz
    have hvanish (j : Axis) : (∑ i, (ν i : ℂ) * T i j) = 0 := by
      have h := hT j
      rw [hqv] at h
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_mul, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum,
        neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hm.ne')
    simp [movingOrderedWaitLowTensorFourier, hz, movingOrderedWaitMatterContraction, hvanish]
  · exact matterFourier_coefficient_eq T q ν hν hm hq hz hT hSym

/-- The pointwise error is global in the low tensor momentum. In particular
no high-energy cutoff on the background leg is needed for this matter term. -/
theorem movingOrderedWait_lowTensorFourier_error (T : Matrix Axis Axis ℂ) (q ν : Space3)
    (hν : ‖ν‖ = 1) {m : ℝ} (hm : 0 < m) (hT : ∀ j, ∑ i, (q i : ℂ) * T i j = 0)
    (hSym : ∀ i j, T i j = T j i) :
    ‖movingOrderedWaitLowTensorFourier T q ν m -
        (-movingOrderedWaitMatterContraction T ν ν / (4 * (‖q‖ : ℂ)))‖ ≤
      (∑ i, ∑ j, ‖T i j‖) / (2*m) := by
  let p := m • ν
  let z := -(q + p)
  let C := movingOrderedWaitMatterContraction T ν ν
  have hp : ‖p‖ = m := by simp [p, norm_smul, abs_of_pos hm, hν]
  have hC := matterContraction_norm_le T ν hν
  have hDen : 0 < 2*m := by positivity
  by_cases hq : q = 0
  · simpa [movingOrderedWaitLowTensorFourier, hq] using
      div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (T i j)) hDen.le
  by_cases hz : z = 0
  · have hqp : q = -p := eq_neg_of_add_eq_zero_left (neg_eq_zero.mp hz)
    have hnorm : ‖q‖ = m := by rw [hqp, norm_neg, hp]
    change ‖(‖z‖ : ℂ) * movingOrderedWaitMatterContraction T p z /
      (2 * (‖q‖ + ‖p‖ + ‖z‖ : ℝ) * (‖q‖ * ‖p‖ * ‖z‖ : ℝ)) - (-C / (4 * (‖q‖ : ℂ)))‖ ≤ _
    simp only [hz, norm_zero, Complex.ofReal_zero, zero_mul, zero_div, zero_sub, norm_neg, norm_div,
      norm_mul, Complex.norm_real, hnorm, show ‖(4 : ℂ)‖ = 4 by norm_num,
      Real.norm_of_nonneg hm.le]
    exact (div_le_div_of_nonneg_right hC (by positivity)).trans
      (div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
        hDen (by linarith))
  let t := ‖q‖ + m + ‖z‖
  have ht : 0 < t := by dsimp only [t]; positivity
  have hq₀ := norm_pos_iff.mpr hq
  have hEq : movingOrderedWaitLowTensorFourier T q ν m =
      (-C / (2 * (‖q‖ : ℂ))) * ((m / t : ℝ) : ℂ) := by
    simpa only [C, t, z, p, norm_neg] using
      matterFourier_coefficient_eq T q ν hν hm hq (neg_ne_zero.mp hz) hT hSym
  have hUpper : ‖z‖ ≤ ‖q‖+m := by simpa only [z, norm_neg, hp] using norm_add_le q p
  have hLower : m ≤ ‖z‖+‖q‖ := by
    simpa only [z, norm_neg, add_sub_cancel_left, hp] using norm_sub_le (q+p) q
  have htm : m ≤ t := by dsimp only [t]; linarith
  have hFrac : ‖m/t-1/2‖ ≤ ‖q‖/m := by
    have hEq' : m/t-1/2 = (m-‖q‖-‖z‖)/(2*t) := by field_simp [ht.ne']; dsimp only [t]; ring
    rw [hEq', norm_div, Real.norm_of_nonneg (show 0 ≤ 2*t by positivity)]
    refine (div_le_div_of_nonneg_right (b := 2 * ‖q‖) ?_ (by positivity)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [show 2 * ‖q‖ / (2*t) = ‖q‖/t by field_simp]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hm htm
  rw [hEq, show (-C/(2*(‖q‖ : ℂ)))*((m/t : ℝ) : ℂ) - (-C/(4*(‖q‖ : ℂ))) =
    (-C/(2*(‖q‖ : ℂ))) * ((m/t - 1/2 : ℝ) : ℂ) by push_cast; ring,
    norm_mul, norm_div, norm_neg, norm_mul, Complex.norm_real, norm_norm,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real]
  calc
    _ ≤ ‖C‖ / (2 * ‖q‖) * (‖q‖ / m) := mul_le_mul_of_nonneg_left hFrac (by positivity)
    _ = ‖C‖ / (2*m) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hC hDen.le

private theorem principalFourier_weighted_norm {y : Amp} (hy : X 2 y)
    {ι : Type*} [Fintype ι] (slot : ι → Component)
    {w : Space3 → ℝ} (hw : MemLp (fun q => w q * momentumDecay q) 2 volume)
    (hw₀ : ∀ q, 0 ≤ w q) :
    Integrable (fun q => w q * ∑ i, ‖y q (slot i)‖) volume ∧
      (∫ q, w q * ∑ i, ‖y q (slot i)‖) ≤
        Fintype.card ι * Real.sqrt (∫ q, (w q * momentumDecay q)^2) * xNorm 2 y := by
  let a (q : Space3) := w q * momentumDecay q
  let b (i : ι) (q : Space3) := ‖xWeight 2 y q (slot i)‖
  have hEq (q : Space3) (i : ι) : w q * ‖y q (slot i)‖ = a q * b i q := by
    have hnorm : ‖xWeight 2 y q (slot i)‖ = (1 + ‖q‖^2) * ‖y q (slot i)‖ := by
      change ‖bracket q ^ 2 • y q (slot i)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), bracket, Real.sq_sqrt (by positivity)]
    change w q * ‖y q (slot i)‖ = a q * ‖xWeight 2 y q (slot i)‖
    rw [hnorm]
    dsimp only [a, momentumDecay]
    field_simp
  have hb (i : ι) : MemLp (b i) 2 volume := (hy.1 (slot i)).norm
  have ha₀ (q : Space3) : 0 ≤ a q := mul_nonneg (hw₀ _) (by unfold momentumDecay; positivity)
  have hi (i : ι) : Integrable (fun q => a q * b i q) volume :=
    hw.integrable_mul (hb i)
  have hsum (q : Space3) :
      w q * ∑ i, ‖y q (slot i)‖ = ∑ i, a q * b i q := by
    simp only [Finset.mul_sum, hEq]
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).congr (ae_of_all _ fun q => (hsum q).symm), ?_⟩
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => hi i]
  have hprice (i : ι) :
      (∫ q, a q * b i q) ≤ Real.sqrt (∫ q, a q ^ 2) * xNorm 2 y := by
    refine (integral_mul_le_sqrt_integral_sq_mul hw (hb i) ha₀
      (fun _ => norm_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (Real.sqrt_le_sqrt (component_sq_le (slot i) hy)).trans_eq ?_
    exact Real.sqrt_sq (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ _i : ι, Real.sqrt (∫ q, a q ^ 2) * xNorm 2 y :=
      Finset.sum_le_sum fun i _ => hprice i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem matterFourier_weighted_norm {y : Amp} (hy : X 2 y)
    {w : Space3 → ℝ} (hw : MemLp (fun q => w q * momentumDecay q) 2 volume)
    (hw₀ : ∀ q, 0 ≤ w q) :
    Integrable (fun q => w q * ∑ i : Axis, ∑ j : Axis, ‖y q (tt i j)‖) volume ∧
      (∫ q, w q * ∑ i : Axis, ∑ j : Axis, ‖y q (tt i j)‖) ≤
        9 * Real.sqrt (∫ q, (w q * momentumDecay q)^2) * xNorm 2 y := by
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Axis, Fintype.card_fin, Nat.reduceMul,
    Nat.cast_ofNat] using principalFourier_weighted_norm hy (fun ij : Axis × Axis => tt ij.1 ij.2)
      hw hw₀

/-- On the uncut Lebesgue Fourier integral the matter row converges to the
TT background contraction with a single inverse-frequency error, uniformly
over spatial phases and unit directions. The physical energy profile only
uses its order-two norm, including in the infrared part of the integral. -/
theorem movingOrderedWait_lowTensorFourier_integral (y : Amp) (hy : SmoothEnergy y)
    (ν x : Space3) (hν : ‖ν‖ = 1) {m : ℝ} (hm : 0 < m) :
    let T (q : Space3) : Matrix Axis Axis ℂ := fun i j => y q (tt i j)
    let row (q : Space3) := cis ⟪q,x⟫_ℝ * movingOrderedWaitLowTensorFourier (T q) q ν m
    let principal (q : Space3) :=
      cis ⟪q,x⟫_ℝ * (-movingOrderedWaitMatterContraction (T q) ν ν / (4 * (‖q‖ : ℂ)))
    Integrable row volume ∧ Integrable principal volume ∧
      ‖(∫ q, row q) - ∫ q, principal q‖ ≤
        9 * Real.sqrt (∫ q : Space3, ((1 + ‖q‖ ^ 2)⁻¹)^2) * xNorm 2 y / (2*m) := by
  intro T row principal
  have hz : xWeight 0 y = y := by funext q; simp [xWeight, weightedAmp]
  have hY : Amplitude y := by simpa only [X, hz] using hy 0
  have hNorm (q : Space3) : ‖cis ⟪q,x⟫_ℝ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hT (i j : Axis) : AEStronglyMeasurable (fun q => T q i j) volume :=
    (hY.1 (tt i j)).aestronglyMeasurable
  have hContract {p z : Space3 → Space3} (hp : Continuous p) (hz : Continuous z) :
      AEStronglyMeasurable (fun q => movingOrderedWaitMatterContraction (T q) (p q) (z q)) volume := by
    unfold movingOrderedWaitMatterContraction
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    refine (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_).mul ?_
    · exact (show Continuous (fun q => ((p q i : ℝ) : ℂ)) by fun_prop).aestronglyMeasurable.mul (hT i j)
    · exact (show Continuous (fun q => ((z q j : ℝ) : ℂ)) by fun_prop).aestronglyMeasurable
  have hPhase : Continuous (fun q => cis ⟪q,x⟫_ℝ) := by unfold cis; fun_prop
  have hP : AEStronglyMeasurable principal volume := by
    apply hPhase.aestronglyMeasurable.mul
    have hDen : Continuous (fun q : Space3 => (4 : ℂ) * (‖q‖ : ℂ)) := by fun_prop
    exact ((hContract (p := fun _ => ν) (z := fun _ => ν) continuous_const continuous_const).neg.aemeasurable.div
      hDen.measurable.aemeasurable).aestronglyMeasurable
  have hRow : AEStronglyMeasurable row volume := by
    apply hPhase.aestronglyMeasurable.mul
    have hz : Continuous (fun q : Space3 => -(q + m • ν)) := by fun_prop
    have hRad : Continuous (fun q : Space3 => (‖-(q + m • ν)‖ : ℂ)) := by fun_prop
    have hDen : Continuous (fun q : Space3 =>
        (2 : ℂ) * (‖q‖ + ‖m • ν‖ + ‖-(q + m • ν)‖ : ℝ) *
            (‖q‖ * ‖m • ν‖ * ‖-(q + m • ν)‖ : ℝ)) := by fun_prop
    exact (((hRad.aestronglyMeasurable.mul
      (hContract (p := fun _ => m • ν) continuous_const hz)).aemeasurable).div
      hDen.measurable.aemeasurable).aestronglyMeasurable
  have hWeight : MemLp (fun q : Space3 => ‖q‖⁻¹ * momentumDecay q) 2 volume := by
    have h : MemLp (fun q => Real.sqrt 2 * (‖positionFourierWeight q‖ * momentumDecay q)) 2 volume :=
      position_weight_memLp.const_mul (Real.sqrt 2)
    refine MemLp.ae_eq (ae_of_all _ fun q => ?_) h
    simp only [positionFourierWeight, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg q))]
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]
  have hInfra := (matterFourier_weighted_norm (hy 2) hWeight (fun _ => by positivity)).1
  have hPi : Integrable principal volume := by
    refine (hInfra.div_const 4).mono' hP (ae_of_all _ fun q => ?_)
    change ‖cis ⟪q,x⟫_ℝ * (-movingOrderedWaitMatterContraction (T q) ν ν / (4 * (‖q‖ : ℂ)))‖ ≤ _
    rw [norm_mul, hNorm, one_mul, norm_div, norm_neg, norm_mul,
      show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_real, norm_norm]
    calc
      _ ≤ (∑ i, ∑ j, ‖T q i j‖) / (4 * ‖q‖) :=
        div_le_div_of_nonneg_right (matterContraction_norm_le _ _ hν) (by positivity)
      _ = _ := by unfold T; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hErr : ∀ᵐ q ∂volume,
      ‖row q - principal q‖ ≤ (∑ i : Axis, ∑ j : Axis, ‖y q (tt i j)‖) / (2*m) := by
    filter_upwards [hY.2] with q hq
    change ‖cis ⟪q,x⟫_ℝ * _ - cis ⟪q,x⟫_ℝ * _‖ ≤ _
    rw [← mul_sub, norm_mul, hNorm, one_mul]
    exact movingOrderedWait_lowTensorFourier_error (T q) q ν hν hm hq.2.2 hq.1
  have hOne : MemLp (fun q : Space3 => (1 : ℝ) * momentumDecay q) 2 volume := by
    simpa only [one_mul] using momentumDecay_memLp
  obtain ⟨hOrd,hPrice⟩ :=
    matterFourier_weighted_norm (hy 2) hOne (fun _ => zero_le_one)
  simp only [one_mul] at hOrd hPrice
  have hErrI : Integrable (fun q => row q - principal q) volume :=
    (hOrd.div_const (2*m)).mono' (hRow.sub hP) hErr
  have hRi : Integrable row volume := by
    exact (hErrI.add hPi).congr (ae_of_all _ fun q => sub_add_cancel (row q) (principal q))
  refine ⟨hRi,hPi,?_⟩
  rw [← integral_sub hRi hPi]
  calc
    _ ≤ ∫ q, ‖row q - principal q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ q, (∑ i : Axis, ∑ j : Axis, ‖y q (tt i j)‖) / (2*m) :=
      integral_mono_ae hErrI.norm (hOrd.div_const (2*m)) hErr
    _ ≤ _ := by
      rw [integral_div]
      exact div_le_div_of_nonneg_right hPrice (by positivity)

/-- The low-tensor matter coefficient tends to the contraction of the
reconstructed real TT configuration with the unit scalar covector.
Both conjugate Fourier rows use the same background and spatial point. -/
theorem movingOrderedWait_lowTensorFourier_position (y : Amp) (hy : SmoothEnergy y)
    (ν x : Space3) (hν : ‖ν‖ = 1) {m : ℝ} (hm : 0 < m) :
    let v := y + realMate y
    let T (q : Space3) : Matrix Axis Axis ℂ := fun i j => v q (tt i j)
    let N := (2 * Real.pi) ^ (-3/2 : ℝ)
    let row (q : Space3) := cis ⟪q,x⟫_ℝ * movingOrderedWaitLowTensorFourier (T q) q ν m
    |N * (∫ q, row q).re + Real.sqrt 2 / 4 *
      ∑ j, ∑ i, ν i * position y (tt i j) x * ν j| ≤
        N * (9 * Real.sqrt (∫ q : Space3, ((1 + ‖q‖ ^ 2)⁻¹)^2) * xNorm 2 v / (2*m)) := by
  intro v T N row
  have hv : SmoothEnergy v := by
    intro n
    change Amplitude (xWeight n v)
    have hadd : xWeight n v = xWeight n y + xWeight n (realMate y) := by
      funext q
      simp only [xWeight, weightedAmp, v, Pi.add_apply, smul_add]
    rw [hadd]
    apply amplitude_add (hy n)
    have heq : xWeight n (realMate y) = realMate (xWeight n y) := by
      funext q i
      simp only [xWeight, weightedAmp, Pi.smul_apply, realMate, Complex.real_smul,
        map_mul, Complex.conj_ofReal, bracket, norm_neg]
    change Amplitude (xWeight n (realMate y))
    rw [heq]
    exact mate_valid (hy n)
  let u (i j : Axis) (q : Space3) := cis ⟪q,x⟫_ℝ *
    (v q (tt i j) / ((Real.sqrt 2 * ‖q‖ : ℝ) : ℂ))
  have hU (i j : Axis) : Integrable (u i j) volume := by
    open QG.Scalar.Geometry in
    let w := energyFourierWeight 2 positionFourierWeight
    have hw : MemLp w 2 volume := by
      simpa only [w, moment_zero] using positionWeightedMoments (j := 0) (m := 2) (by omega)
    have hB : MemLp (fun q => fourierSlot 1 (tt i j) (QG.Canonical.BH.RegularFlow.coordinates 2 y) q)
        2 volume := Lp.memLp _
    have hF : MemLp (fun q => fourierKernel w x q) 2 volume := Lp.memLp _
    apply (hF.integrable_mul hB).congr
    filter_upwards [fourierKernel_ae hw x, fourierSlot_ae (hy 2) 1 (tt i j)] with q hF hB
    change fourierKernel w x q * fourierSlot 1 (tt i j)
      (QG.Canonical.BH.RegularFlow.coordinates 2 y) q = _
    rw [hF, hB]
    simp only [w, energyFourierWeight, positionFourierWeight, Complex.real_smul,
      Complex.ofReal_inv, one_smul, u, v, Pi.add_apply, div_eq_mul_inv]
    have hn : ((bracket q ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (by unfold bracket; positivity))
    calc
      _ = cis ⟪q,x⟫_ℝ * (((bracket q ^ 2 : ℝ) : ℂ)⁻¹ * ((bracket q ^ 2 : ℝ) : ℂ)) *
        (((Real.sqrt 2 * ‖q‖ : ℝ) : ℂ)⁻¹ * (y q (tt i j) + realMate y q (tt i j))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hn, mul_one, mul_comm ((↑(Real.sqrt 2 * ‖q‖) : ℂ)⁻¹)]
  let a (q : Space3) := cis ⟪q,x⟫_ℝ *
    (-movingOrderedWaitMatterContraction (T q) ν ν / (4 * (‖q‖ : ℂ)))
  have ha (q : Space3) :
      a q = (-(Real.sqrt 2 : ℂ)/4) *
        ∑ j, ∑ i, (ν i : ℂ) * u i j q * (ν j : ℂ) := by
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    unfold a movingOrderedWaitMatterContraction u
    simp only [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hq : q = 0
    · simp [hq]
    have hq₀ := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hq).ne'
    push_cast
    field_simp [hsq, hq₀]; ring
  have hUi (i j : Axis) : Integrable (fun q => (ν i : ℂ) * u i j q * (ν j : ℂ)) volume :=
    ((hU i j).const_mul _).mul_const _
  have hRead (i j : Axis) : N * (∫ q, u i j q).re = position y (tt i j) x := rfl
  have hPrincipal : N * (∫ q, a q).re =
      -(Real.sqrt 2 / 4) * ∑ j, ∑ i, ν i * position y (tt i j) x * ν j := by
    simp_rw [ha]
    rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ fun i _ => hUi i j)]
    simp_rw [integral_finsetSum _ (fun i _ => hUi i _), integral_mul_const, integral_const_mul]
    rw [show (-(Real.sqrt 2 : ℂ)/4) = ((-(Real.sqrt 2 / 4) : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.re_sum]
    simp only [← hRead, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hN : 0 ≤ N := Real.rpow_nonneg (by positivity) _
  have h := (movingOrderedWait_lowTensorFourier_integral v hv ν x hν hm).2.2
  change ‖(∫ q, row q) - ∫ q, a q‖ ≤ _ at h
  calc
    _ = N * |((∫ q, row q) - ∫ q, a q).re| := by
      rw [Complex.sub_re, ← abs_of_nonneg hN, ← abs_mul, abs_of_nonneg hN, mul_sub, hPrincipal]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) hN


end QG.Scalar.Fields
