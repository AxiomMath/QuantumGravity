import QG.Oscillator.Shifts
import QG.Oscillator.Flights
import QG.Spectral.Weights

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Oscillator

open ScalarModel Spectral Recognition

variable {H : Hilbert} {n r : ℕ} {a : ℝ}

private theorem band_bounded_eigen (E : Spectrum H) {v : H.E} {e : ℝ}
    (he : Graph E.operator v (e • v)) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    E.bounded g v = g e • v := by
  let f : ℝ → ℂ := freq + fun _ => -(e : ℂ)
  have hf : Measurable f := freqMeas.add measurable_const
  have he' : Graph (E.mult freq) v ((e : ℂ) • v) := by
    change Graph (E.mult freq) v (e • v) at he
    simpa only [Complex.coe_smul] using he
  have hz : Graph (E.mult f) v 0 := by
    simpa only [neg_smul, add_neg_cancel] using
      graphAdd freqMeas measurable_const he' (graphConst E v (-(e : ℂ)))
  have hi := (E.domain f hf v).mp hz.choose
  have hI : (∫ t, ‖f t‖ ^ 2 ∂E.law v) = 0 := by
    rw [← graphNorm E hf hz]
    simp
  have hzero : ∀ᵐ t ∂E.law v, ‖f t‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi).mp hI
  have hconst : g =ᵐ[E.law v] fun _ => g e := by
    filter_upwards [hzero] with t ht
    have hft := norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
    have hte : t = e := Complex.ofReal_injective
      (sub_eq_zero.mp (by simpa only [f, Pi.add_apply, freq, sub_eq_add_neg] using hft))
    simp [hte]
  exact graphUnique (graphBounded E hg v)
    ((graphCongr E hg.1 measurable_const hconst).mpr (graphConst E v (g e)))

private theorem flight_eigen_coord_norm_le (E : Spectrum H)
    (b : HilbertBasis (Occupation n) ℂ H.E) (ζ : {z : ℂ // 0 ≤ z.re}) (x : H.E)
    {j : Occupation n} {e : ℝ} (he : Graph E.operator (b j) (e • b j)) :
    ‖b.repr (flight E ζ x) j‖ ≤ ‖b.repr x j‖ := by
  let f : ℝ → ℂ := fun t => Complex.exp (-ζ.val * (max 0 t : ℝ))
  have hnorm (t : ℝ) : ‖f t‖ ≤ 1 := by
    dsimp only [f]
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ζ.property) (le_max_left _ _)
  have hf : IsBoundedBorel f := ⟨by dsimp [f]; fun_prop, 1, hnorm⟩
  have hflight : flight E ζ = E.bounded f := rfl
  rw [hflight, b.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    boundedAdj E hf, band_bounded_eigen E he (bbStar hf), inner_smul_left,
    b.repr_apply_apply, norm_mul]
  simpa using mul_le_mul_of_nonneg_right (hnorm e) (norm_nonneg ⟪b j, x⟫_ℂ)

private theorem coord_sum_sq_le (b : HilbertBasis (Occupation n) ℂ H.E) (x : H.E)
    (s : Finset (Occupation n)) : ∑ j ∈ s, ‖b.repr x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (b.repr x) s

private theorem low_band_sum_sq_le (b : HilbertBasis (Occupation n) ℂ H.E)
    (ha : 0 ≤ a) (x : H.E) (s : Finset (Occupation n))
    (hs : ∀ j ∈ s, level j ≤ r ∨ b.repr x j = 0) :
    ∑ j ∈ s, ‖(growth a j : ℂ) * b.repr x j‖ ^ 2 ≤
      (Real.exp (a * Real.sqrt (1 + (r : ℝ))) * ‖x‖) ^ 2 := by
  let K := Real.exp (a * Real.sqrt (1 + (r : ℝ)))
  calc
    _ ≤ ∑ j ∈ s, K ^ 2 * ‖b.repr x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      rcases hs j hj with h | h
      · have hw : growth a j ≤ K := by
          apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ha)
          exact add_le_add le_rfl (Nat.cast_le.mpr h)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (growth_pos a j).le, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (growth_pos a j).le hw 2) (sq_nonneg _)
      · simp [h]
    _ = K ^ 2 * ∑ j ∈ s, ‖b.repr x j‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left (coord_sum_sq_le b x s) (sq_nonneg _)
    _ = _ := (mul_pow K ‖x‖ 2).symm

/-- The weight at the upper edge of the band bounds the weighted norm on the band. -/
theorem lowBand_growth_bound (b : HilbertBasis (Occupation n) ℂ H.E)
    (ha : 0 ≤ a) (x : H.E) (hx : ∀ j, r < level j → b.repr x j = 0) :
    (weightSpectrum b (growth a)).graphBound 1 x
      (Real.exp (a * Real.sqrt (1 + (r : ℝ))) * ‖x‖) := by
  apply (weightBoundIff b (growth a) 1 x (by positivity)).mpr
  intro s
  simp only [Real.rpow_one]
  apply low_band_sum_sq_le b ha x s
  intro j _
  by_cases hj : level j ≤ r
  · exact Or.inl hj
  · exact Or.inr (hx j (lt_of_not_ge hj))

/-- Flight preserves the growth domain uniformly when the high occupation rows are eigenvectors. -/
theorem band_flight_bound (b : HilbertBasis (Occupation n) ℂ H.E) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Spectrum H, E.nonnegative →
      (∀ j, r < level j → ∃ e : ℝ, Graph E.operator (b j) (e • b j)) →
      ∀ (ζ : {z : ℂ // 0 ≤ z.re}) (x y : H.E),
        Graph ((weightSpectrum b (growth a)).power 1) x y →
        (weightSpectrum b (growth a)).graphBound 1 (flight E ζ x) (C * ‖y‖) := by
  let K := Real.exp (a * Real.sqrt (1 + (r : ℝ)))
  have hK : 0 < K := Real.exp_pos _
  refine ⟨K + 1, by positivity, ?_⟩
  intro E _ hE ζ x y hxy
  have hc : 0 ≤ (K + 1) * ‖y‖ := by positivity
  apply (weightBoundIff b (growth a) 1 (flight E ζ x) hc).mpr
  intro s
  simp only [Real.rpow_one]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => level j ≤ r)]
  have hlow : ∑ j ∈ s.filter (fun j => level j ≤ r),
      ‖(growth a j : ℂ) * b.repr (flight E ζ x) j‖ ^ 2 ≤ (K * ‖y‖) ^ 2 := by
    refine (low_band_sum_sq_le b ha _ _ (fun j hj => Or.inl (Finset.mem_filter.mp hj).2)).trans ?_
    have hn := (flight_norm_le E ζ x).trans
      (energy_norm_le (weightNonnegative b _ (growth_one ha)) 1 (by simpa using hxy))
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hn hK.le) 2
  have hhigh : ∑ j ∈ s.filter (fun j => ¬ level j ≤ r),
      ‖(growth a j : ℂ) * b.repr (flight E ζ x) j‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum ?_) (coord_sum_sq_le b y _)
    intro j hj
    obtain ⟨e, he⟩ := hE j (lt_of_not_ge (Finset.mem_filter.mp hj).2)
    have hy := (weightGraph b (growth a) 1 x y).mp hxy j
    rw [Real.rpow_one] at hy
    rw [hy, norm_mul, norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (flight_eigen_coord_norm_le E b ζ x he) (norm_nonneg _)) 2
  refine (add_le_add hlow hhigh).trans ?_
  nlinarith [mul_nonneg hK.le (sq_nonneg ‖y‖)]

end QG.Oscillator
