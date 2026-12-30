import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarCut

/-! Nonnegative physical Fourier moments of the real Cauchy cutoff errors. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped BigOperators Classical SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open PressureFillingWeylHilbert (ComponentSpace)

/-- The radial moment density of a real potential in physical radian momentum. -/
def collarFourierMomentDensity (m : ℕ) (v : Test) (k : Space3) : ℝ :=
  ‖k‖ ^ m * ‖transformSchwartz v k‖ ^ 2

/-- The moment of the physical Fourier profile under three-dimensional Lebesgue measure. -/
def collarFourierMoment (m : ℕ) (v : Test) : ℝ :=
  ∫ k, collarFourierMomentDensity m v k

theorem integrable_collarFourierMomentDensity (m : ℕ) (v : Test) :
    Integrable (collarFourierMomentDensity m v) volume := by
  let f := transformSchwartz v
  let B := SchwartzMap.seminorm ℝ 0 0 f
  apply ((f.integrable_pow_mul volume m).const_mul B).mono'
  · exact ((continuous_norm.pow m).mul (f.continuous.norm.pow 2)).aestronglyMeasurable
  · refine ae_of_all _ fun k => ?_
    change ‖‖k‖ ^ m * ‖f k‖ ^ 2‖ ≤ B * (‖k‖ ^ m * ‖f k‖)
    rw [Real.norm_of_nonneg (by positivity), pow_two]
    calc
      _ ≤ ‖k‖ ^ m * (B * ‖f k‖) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f k) (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := by ring

/-- An integrable physical Fourier moment with a specified upper bound. -/
structure CollarFourierMomentBound (m : ℕ) (v : Test) (bound : ℝ) : Prop where
  integrable : Integrable (collarFourierMomentDensity m v) volume
  integral_le : collarFourierMoment m v ≤ bound

/-- A single moment bound for each of the two scalar errors and all components
of the two inverse fourth-order TT errors of one physical cutoff. -/
structure CollarCutFourierMoments (m : ℕ) (χ q p : Test) (Q P : TensorTest) (bound : ℝ → ℝ) : Prop where
  positionScalar : CollarFourierMomentBound m (collarCutError χ q) (bound (-1 / 2))
  momentumScalar : CollarFourierMomentBound m (collarCutError χ p) (bound (1 / 2))
  positionTensor : ∀ i j, CollarFourierMomentBound m (collarCutError χ (Q i j)) (bound (-9 / 2))
  momentumTensor : ∀ i j, CollarFourierMomentBound m (collarCutError χ (P i j)) (bound (-7 / 2))

private theorem collarDerivativeSymbol_ofFn (n : ℕ) (s : Fin n → Axis) (k : Space3) :
    ‖collarDerivativeSymbol (List.ofFn s) k‖ ^ (2 : ℕ) = ∏ i, (k (s i)) ^ (2 : ℕ) := by
  simp only [collarDerivativeSymbol, List.map_ofFn, List.prod_ofFn, norm_prod, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, Function.comp_apply]
  rw [← Finset.prod_pow]
  simp only [sq_abs]

private theorem collarFourierMoment_even_density (n : ℕ) (v : Test) (k : Space3) :
    collarFourierMomentDensity (2 * n) v k =
      ∑ s : Fin n → Axis, ‖transformSchwartz (collarTestDerivative (List.ofFn s) v) k‖ ^ (2 : ℕ) := by
  unfold collarFourierMomentDensity
  rw [pow_mul, EuclideanSpace.real_norm_sq_eq, Fintype.sum_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [transformSchwartz_collarTestDerivative, norm_mul, mul_pow, collarDerivativeSymbol_ofFn]

private theorem collarFourierMoment_two_norm (f : 𝓢(Space3, ℂ)) :
    (∫ k, ‖f k‖ ^ (2 : ℕ)) = ‖f.toLp 2 volume‖ ^ (2 : ℕ) := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

/-- Exact expansion of an even physical Fourier moment in squared Cartesian
position derivative norms, with each ordered axis list counted once. -/
theorem collarFourierMoment_even_eq {a : ℝ} (ha : 0 < a) (n : ℕ) (v : Test) :
    collarFourierMoment (2 * n) v =
      ∑ s : Fin n → Axis, ‖collarTestLp ha (collarTestDerivative (List.ofFn s) v)‖ ^ (2 : ℕ) := by
  unfold collarFourierMoment
  simp_rw [collarFourierMoment_even_density]
  rw [integral_finsetSum _ (fun s _ =>
    (integrable_collarFourierMomentDensity 0 (collarTestDerivative (List.ofFn s) v)).congr
      (ae_of_all _ fun k => by simp only [collarFourierMomentDensity, pow_zero, one_mul]))]
  simp_rw [collarFourierMoment_two_norm, norm_collarTestLp_eq_fourier]

private theorem collarFourierMoment_odd_le (n : ℕ) (v : Test) {t : ℝ} (ht : 0 < t) :
    collarFourierMoment (2 * n + 1) v ≤
      (t * collarFourierMoment (2 * n) v + t⁻¹ * collarFourierMoment (2 * (n + 1)) v) / 2 := by
  let f := collarFourierMomentDensity (2 * n) v
  let g := collarFourierMomentDensity (2 * (n + 1)) v
  have hInt : Integrable (fun k => (t * f k + t⁻¹ * g k) / 2) volume :=
    (((integrable_collarFourierMomentDensity _ v).const_mul t).add
      ((integrable_collarFourierMomentDensity _ v).const_mul t⁻¹)).div_const 2
  calc
    _ ≤ ∫ k, (t * f k + t⁻¹ * g k) / 2 := by
      refine integral_mono (integrable_collarFourierMomentDensity _ v) hInt fun k => ?_
      let r := ‖k‖
      have hArithmetic : r ≤ (t + t⁻¹ * r ^ 2) / 2 := by
        apply (mul_le_mul_iff_right₀ ht).mp
        calc
          _ ≤ (t ^ 2 + r ^ 2) / 2 := by nlinarith [sq_nonneg (t - r)]
          _ = _ := by field_simp
      have hFactor : 0 ≤ r ^ (2 * n) * ‖transformSchwartz v k‖ ^ 2 := by positivity
      change r ^ (2 * n + 1) * ‖transformSchwartz v k‖ ^ 2 ≤ _
      calc
        _ = r * (r ^ (2 * n) * ‖transformSchwartz v k‖ ^ 2) := by rw [pow_succ]; ring
        _ ≤ ((t + t⁻¹ * r ^ 2) / 2) * (r ^ (2 * n) * ‖transformSchwartz v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hArithmetic hFactor
        _ = _ := by
          simp only [f, g, collarFourierMomentDensity, show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
          change _ = (t * (r ^ (2 * n) * ‖transformSchwartz v k‖ ^ 2) +
            t⁻¹ * (r ^ (2 * n) * r ^ 2 * ‖transformSchwartz v k‖ ^ 2)) / 2
          ring
    _ = _ := by
      rw [integral_div, integral_add ((integrable_collarFourierMomentDensity _ v).const_mul t)
        ((integrable_collarFourierMomentDensity _ v).const_mul t⁻¹), integral_const_mul, integral_const_mul]
      rfl

private theorem collarMoment_even_scale {t : ℝ} (ht : 0 < t) (w : ℝ) (n : ℕ) :
    (t ^ w * t ^ n) ^ (2 : ℕ) = t ^ (2 * w + ((2 * n : ℕ) : ℝ)) := by
  rw [← Real.rpow_natCast t n, ← Real.rpow_add ht, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
  congr 1
  push_cast
  ring

private def collarMomentBound (t K : ℝ) (m N : ℕ) (readSize C w : ℝ) : ℝ :=
  t ^ (2 * w + (m : ℝ)) * (C * (K ^ N)⁻¹ * readSize) ^ (2 : ℕ)

private theorem gatedCollarCauchyCutFourierEvenMoment_tail {α β d b ρ R : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ) (hr : 0 < b + ρ) (hR : b + ρ < R)
    (n N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum α β d K a h) q p Q P →
          CollarCutFourierMoments (2 * n) (scaledCollarCutoff ha (collarBump hr hR)) q p Q P
            (collarMomentBound (K / a) K (2 * n) N (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)) C) := by
  have hEach (s : Fin n → Axis) :=
    gatedCollarCauchyCutDerivative_tail hα hβ hd hρ hr hR (List.ofFn s) N
  choose D hD hTail using hEach
  let B := ∑ s, D s
  let count : ℝ := Fintype.card (Fin n → Axis)
  have hB : 0 ≤ B := Finset.sum_nonneg fun s _ => hD s
  have hCount : 0 ≤ count := by dsimp [count]; positivity
  refine ⟨Real.sqrt count * B, mul_nonneg (Real.sqrt_nonneg _) hB, ?_⟩
  intro K a hK ha h hSupp ℏ z q p Q P hRead
  let χ := scaledCollarCutoff ha (collarBump hr hR)
  let t := K / a
  let readSize := Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)
  have ht : 0 < t := div_pos (zero_lt_one.trans_le hK) ha
  have hSize : 0 ≤ readSize := by dsimp [readSize]; positivity
  have hKinv : 0 ≤ (K ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg (zero_le_one.trans hK) _)
  have single (w : ℝ) (v : Test)
      (hv : ∀ s : Fin n → Axis,
        ‖collarTestLp ha (collarTestDerivative (List.ofFn s) (collarCutError χ v))‖ ≤
          (t ^ w * t ^ n) * (D s * (K ^ N)⁻¹ * readSize)) :
      CollarFourierMomentBound (2 * n) (collarCutError χ v)
        (collarMomentBound t K (2 * n) N readSize (Real.sqrt count * B) w) := by
    refine ⟨integrable_collarFourierMomentDensity _ _, ?_⟩
    rw [collarFourierMoment_even_eq ha]
    calc
      _ ≤ ∑ _s : Fin n → Axis, ((t ^ w * t ^ n) * (B * (K ^ N)⁻¹ * readSize)) ^ (2 : ℕ) := by
        refine Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (norm_nonneg _) ((hv s).trans ?_) 2
        have hs : D s ≤ B := Finset.single_le_sum (fun i _ => hD i) (Finset.mem_univ s)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hKinv) hSize)
          (mul_nonneg (Real.rpow_nonneg ht.le _) (pow_nonneg ht.le _))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change count * ((t ^ w * t ^ n) * (B * (K ^ N)⁻¹ * readSize)) ^ (2 : ℕ) = _
        unfold collarMomentBound
        rw [mul_pow, collarMoment_even_scale ht]
        conv_lhs => rw [← Real.sq_sqrt hCount]
        ring
  have hBounds (s : Fin n → Axis) := hTail s K a hK ha h hSupp ℏ z q p Q P hRead
  refine ⟨single _ q (fun s => ?_), single _ p (fun s => ?_), fun i j => single _ (Q i j) (fun s => ?_),
    fun i j => single _ (P i j) (fun s => ?_)⟩
  · simpa only [List.length_ofFn] using (hBounds s).1
  · simpa only [List.length_ofFn] using (hBounds s).2.1
  · simpa only [List.length_ofFn] using (hBounds s).2.2.1 i j
  · simpa only [List.length_ofFn] using (hBounds s).2.2.2 i j

private theorem collarMomentBound_mono {t K readSize C D w : ℝ} {m N : ℕ}
    (ht : 0 < t) (hK : 0 ≤ K) (hSize : 0 ≤ readSize) (hC : 0 ≤ C) (hCD : C ≤ D) :
    collarMomentBound t K m N readSize C w ≤ collarMomentBound t K m N readSize D w := by
  unfold collarMomentBound
  have hKinv : 0 ≤ (K ^ N)⁻¹ := inv_nonneg.mpr (pow_nonneg hK _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hC hKinv) hSize)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hKinv) hSize) 2)
    (Real.rpow_nonneg ht.le _)

private theorem collarMomentBound_odd_average {t : ℝ} (ht : 0 < t) (K : ℝ) (n N : ℕ)
    (readSize C w : ℝ) :
    (t * collarMomentBound t K (2 * n) N readSize C w +
      t⁻¹ * collarMomentBound t K (2 * (n + 1)) N readSize C w) / 2 =
      collarMomentBound t K (2 * n + 1) N readSize C w := by
  have hLow : t * t ^ (2 * w + ((2 * n : ℕ) : ℝ)) = t ^ (2 * w + ((2 * n + 1 : ℕ) : ℝ)) := by
    calc
      _ = t ^ (1 : ℝ) * t ^ (2 * w + ((2 * n : ℕ) : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht]; congr 1; push_cast; ring
  have hHigh : t⁻¹ * t ^ (2 * w + ((2 * (n + 1) : ℕ) : ℝ)) =
      t ^ (2 * w + ((2 * n + 1 : ℕ) : ℝ)) := by
    calc
      _ = t ^ (-1 : ℝ) * t ^ (2 * w + ((2 * (n + 1) : ℕ) : ℝ)) := by rw [Real.rpow_neg_one]
      _ = _ := by rw [← Real.rpow_add ht]; congr 1; push_cast; ring
  simp only [collarMomentBound, ← mul_assoc, hLow, hHigh]
  ring

/-- A uniform moment estimate for the actual four cutoff errors. The cutoff,
scales and Cauchy potentials are the same as in the derivative estimate.
The constant is independent of the positive length, frequency K ≥ 1, field
parameter, complex prefactor, supported input and TT indices. -/
theorem gatedCollarCauchyCutFourierMoment_tail {α β d b ρ R : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ) (hr : 0 < b + ρ) (hR : b + ρ < R)
    (m N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 1 ≤ K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum α β d K a h) q p Q P →
          CollarCutFourierMoments m (scaledCollarCutoff ha (collarBump hr hR)) q p Q P
            (fun w => (K / a) ^ (2 * w + (m : ℝ)) *
              (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖))) ^ (2 : ℕ)) := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, m = 2 * n ∨ m = 2 * n + 1 := ⟨m / 2, by omega⟩
  · exact gatedCollarCauchyCutFourierEvenMoment_tail hα hβ hd hρ hr hR n N
  obtain ⟨CL, hCL, hLower⟩ := gatedCollarCauchyCutFourierEvenMoment_tail hα hβ hd hρ hr hR n N
  obtain ⟨CH, hCH, hUpper⟩ := gatedCollarCauchyCutFourierEvenMoment_tail hα hβ hd hρ hr hR (n + 1) N
  let C := CL + CH
  refine ⟨C, add_nonneg hCL hCH, ?_⟩
  intro K a hK ha h hSupp ℏ z q p Q P hRead
  let t := K / a
  let readSize := Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)
  have ht : 0 < t := div_pos (zero_lt_one.trans_le hK) ha
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hSize : 0 ≤ readSize := by dsimp [readSize]; positivity
  have hLC : CL ≤ C := le_add_of_nonneg_right hCH
  have hHC : CH ≤ C := le_add_of_nonneg_left hCL
  have single (w : ℝ) (v : Test)
      (hL : CollarFourierMomentBound (2 * n) v (collarMomentBound t K (2 * n) N readSize CL w))
      (hH : CollarFourierMomentBound (2 * (n + 1)) v (collarMomentBound t K (2 * (n + 1)) N readSize CH w)) :
      CollarFourierMomentBound (2 * n + 1) v (collarMomentBound t K (2 * n + 1) N readSize C w) := by
    refine ⟨integrable_collarFourierMomentDensity _ _, ?_⟩
    have hLower' := hL.integral_le.trans (collarMomentBound_mono ht hK₀ hSize hCL hLC)
    have hUpper' := hH.integral_le.trans (collarMomentBound_mono ht hK₀ hSize hCH hHC)
    calc
      _ ≤ (t * collarFourierMoment (2 * n) v + t⁻¹ * collarFourierMoment (2 * (n + 1)) v) / 2 :=
        collarFourierMoment_odd_le n v ht
      _ ≤ (t * collarMomentBound t K (2 * n) N readSize C w +
          t⁻¹ * collarMomentBound t K (2 * (n + 1)) N readSize C w) / 2 :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hLower' ht.le)
            (mul_le_mul_of_nonneg_left hUpper' (inv_nonneg.mpr ht.le))) (by norm_num)
      _ = _ := collarMomentBound_odd_average ht K n N readSize C w
  have hL := hLower K a hK ha h hSupp ℏ z q p Q P hRead
  have hH := hUpper K a hK ha h hSupp ℏ z q p Q P hRead
  exact ⟨single _ _ hL.positionScalar hH.positionScalar, single _ _ hL.momentumScalar hH.momentumScalar,
    fun i j => single _ _ (hL.positionTensor i j) (hH.positionTensor i j),
    fun i j => single _ _ (hL.momentumTensor i j) (hH.momentumTensor i j)⟩

end QG.Scalar.Binding
