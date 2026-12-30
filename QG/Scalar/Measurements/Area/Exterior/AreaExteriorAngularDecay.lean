import QG.Scalar.Measurements.Area.Exterior.AreaExteriorAngularOutgoing
import Mathlib.MeasureTheory.Integral.Prod

/-! Decay of the corrected, momentum-scaled null angular coefficient. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

private def exteriorUnitPhase (a : ℝ) : ℂ := Complex.exp (Complex.I * (a : ℂ))

private theorem exteriorUnitPhase_norm (a : ℝ) : ‖exteriorUnitPhase a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal a

private theorem exteriorAngularIntegral_bound (P : ℝ → ℂ) (a : ℝ) :
    ‖exteriorAngularIntegral (Complex.I * (a : ℂ)) P‖ ≤ ∫ u in (-1 : ℝ)..1, ‖P u‖ := by
  have hs : (-1 : ℝ) ≤ 1 := by norm_num
  refine (intervalIntegral.norm_integral_le_integral_norm hs).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro u _
  have h : (Complex.I * (a : ℂ)) * (1 + (u : ℂ)) = Complex.I * (↑(a*(1+u)) : ℂ) := by
    push_cast
    ring
  change ‖Complex.exp (Complex.I * (a : ℂ) * (1 + (u : ℂ))) * P u‖ = ‖P u‖
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem exteriorAngularIntegral_measurable {P : ℝ → ℂ} (hP : Continuous P)
    (p : ℝ) : StronglyMeasurable (fun r : ℝ =>
      exteriorAngularIntegral (Complex.I * (p : ℂ) * (r : ℂ)) P) := by
  rw [show (fun r : ℝ => exteriorAngularIntegral (Complex.I * (p : ℂ) * (r : ℂ)) P) =
    fun r : ℝ => ∫ u in Ioc (-1 : ℝ) 1,
      Complex.exp (Complex.I * (p : ℂ) * (r : ℂ) * (1 + (u : ℂ))) * P u from by
    funext r
    exact intervalIntegral.integral_of_le (by norm_num)]
  apply StronglyMeasurable.integral_prod_right
  fun_prop

/-- The same ray integral as in the Fourier gain calculation, before the
constant angular and radial Fourier normalizations. -/
def exteriorAngularRay (f : ℝ → ℝ) (P : ℝ → ℂ) (p : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), ((r * deriv f r : ℝ) : ℂ) *
    exteriorAngularIntegral (Complex.I * (p : ℂ) * (r : ℂ)) P

/-- At order n+2 the outgoing terms use radial integration by parts,
the first n+1 vertex terms vanish, and only the last vertex coefficient
and one angular remainder contribute. The bound is per angular
coefficient, with no dependence on a choice of angular basis. -/
theorem exteriorAngularRay_decay {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0)
    {P : ℝ → ℂ} (hP : ContDiff ℝ ∞ P) {p : ℝ} (hp : p ≠ 0) (n : ℕ)
    (hMom : ∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv f r) = 0) :
    |p|^(n+2) * ‖exteriorAngularRay f P p‖ ≤
      (∑ k ∈ Finset.range (n+2), ‖iteratedDeriv k P 1‖ *
        ∫ r, ‖iteratedDeriv (n+2-(k+1))
          (fun r => (exteriorAngularWeight f k r : ℂ)) r‖) +
      (‖iteratedDeriv (n+1) P (-1)‖ + ∫ u in (-1 : ℝ)..1, ‖iteratedDeriv (n+2) P u‖) *
        ∫ r, |exteriorAngularWeight f (n+1) r| := by
  let z : ℂ := Complex.I * (p : ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp)
  let W (k : ℕ) (r : ℝ) : ℂ := (exteriorAngularWeight f k r : ℂ)
  let c (k : ℕ) := (-1 : ℂ)^k / z^(k+1)
  let A (k : ℕ) (r : ℝ) := (c k * iteratedDeriv k P 1) * (exteriorUnitPhase (2*p*r) * W k r)
  let V (k : ℕ) (r : ℝ) := (c k * iteratedDeriv k P (-1)) * W k r
  let R (r : ℝ) := c (n+1) * (-1) * W (n+1) r *
    exteriorAngularIntegral (z * (r : ℂ)) (iteratedDeriv (n+2) P)
  have hW (k : ℕ) : Continuous (W k) := Complex.continuous_ofReal.comp
    (exteriorAngularWeight_smooth hf hs k).continuous
  have hWK (k : ℕ) : HasCompactSupport (W k) :=
    (exteriorAngularWeight_compact hc k).comp_left Complex.ofReal_zero
  have hW0 (k : ℕ) {r : ℝ} (hr : r ∉ Ioi (0 : ℝ)) : W k r = 0 := by
    simp only [W, exteriorAngularWeight,
      image_eq_zero_of_notMem_tsupport (fun h => hr (hs (tsupport_deriv_subset h))),
      zero_mul, Complex.ofReal_zero]
  have hAi (k : ℕ) : Integrable (A k) := by
    apply Integrable.const_mul
    apply Continuous.integrable_of_hasCompactSupport _ (hWK k).mul_left
    unfold exteriorUnitPhase
    fun_prop
  have hVi (k : ℕ) : Integrable (V k) :=
    ((hW k).integrable_of_hasCompactSupport (hWK k)).const_mul _
  have hAngular (r : ℝ) :
      ‖exteriorAngularIntegral (z * (r : ℂ)) (iteratedDeriv (n+2) P)‖ ≤
        ∫ u in (-1 : ℝ)..1, ‖iteratedDeriv (n+2) P u‖ := by
    simpa only [z, Complex.ofReal_mul, mul_assoc] using exteriorAngularIntegral_bound
      (iteratedDeriv (n+2) P) (p*r)
  let B : ℝ := ∫ u in (-1 : ℝ)..1, ‖iteratedDeriv (n+2) P u‖
  have hBi : Integrable (fun r => (‖c (n+1)‖ * B) * ‖W (n+1) r‖) :=
    (((hW _).integrable_of_hasCompactSupport (hWK _)).norm).const_mul _
  have hRbound (r : ℝ) : ‖R r‖ ≤ (‖c (n+1)‖ * B) * ‖W (n+1) r‖ := by
    simp only [R, norm_mul, norm_neg, norm_one, mul_one]
    calc
      _ ≤ ‖c (n+1)‖ * ‖W (n+1) r‖ * B :=
        mul_le_mul_of_nonneg_left (hAngular r) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hB₀ : 0 ≤ B :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hRi : Integrable R := by
    refine hBi.mono ?_ (ae_of_all _ (fun r => ?_))
    · exact (((hW _).stronglyMeasurable.const_mul (c (n+1) * (-1))).mul
        (exteriorAngularIntegral_measurable (hP.continuous_iteratedDeriv _ (by simp)) p)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg _) hB₀) (norm_nonneg _))]
      exact hRbound r
  have hPoint (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ((r * deriv f r : ℝ) : ℂ) * exteriorAngularIntegral (z * (r : ℂ)) P =
        (∑ k ∈ Finset.range (n+2), (A k r - V k r)) + R r := by
    have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
    have hExp : Complex.exp (2 * (z * (r : ℂ))) = exteriorUnitPhase (2*p*r) := by
      unfold exteriorUnitPhase
      congr 1
      push_cast
      dsimp [z]
      ring
    rw [exteriorAngularIntegral_endpoints hP (mul_ne_zero hz hr₀) (n+2),
      hExp, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      simp only [A, V, c, W, exteriorAngularWeight, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_inv, mul_pow, pow_succ]
      field_simp
      simp only [one_div, inv_pow]
      field_simp
    · simp only [R, c, W, exteriorAngularWeight, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_inv, mul_pow, pow_succ]
      field_simp
      simp only [one_div, inv_pow]
      field_simp
  have hAV (k : ℕ) (_ : k ∈ Finset.range (n+2)) :
      IntegrableOn (fun r => A k r - V k r) (Ioi (0 : ℝ)) :=
    ((hAi k).sub (hVi k)).integrableOn
  have hAeq (k : ℕ) : (∫ r in Ioi (0 : ℝ), A k r) = exteriorAngularOutgoing f P p k := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun r hr => by simp [A, hW0 k hr]), exteriorAngularOutgoing, ← integral_const_mul]
    rfl
  have hVP (k : ℕ) :
      (fun r => V k r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun r => ((r * deriv f r : ℝ) : ℂ) *
          (((-1 : ℂ)^k / (z * (r : ℂ))^(k+1)) * iteratedDeriv k P (-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hr).ne'
    simp only [V, c, W, exteriorAngularWeight, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, mul_pow, pow_succ]
    field_simp
    simp only [one_div, inv_pow]
    field_simp
  have hVsum : (∑ k ∈ Finset.range (n+1), ∫ r in Ioi (0 : ℝ), V k r) = 0 := by
    rw [← integral_finsetSum _ (fun k _ => (hVi k).integrableOn)]
    refine (integral_congr_ae ?_).trans (exteriorAngularVertex_integral_eq_zero hf hc hs hMom hz P)
    have h := eventually_all_finset (Finset.range (n+1)) (l := ae (volume.restrict (Ioi (0 : ℝ)))) (p := fun k r =>
      V k r = ((r * deriv f r : ℝ) : ℂ) *
        (((-1 : ℂ)^k / (z * (r : ℂ))^(k+1)) * iteratedDeriv k P (-1)))
    filter_upwards [h.mpr (fun k _ => hVP k)] with r hr
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hr
  have hRay : exteriorAngularRay f P p =
      (∑ k ∈ Finset.range (n+2), exteriorAngularOutgoing f P p k) -
      (∫ r in Ioi (0 : ℝ), V (n+1) r) + ∫ r in Ioi (0 : ℝ), R r := by
    unfold exteriorAngularRay
    rw [integral_congr_ae (ae_restrict_mem measurableSet_Ioi |>.mono hPoint),
      integral_add (integrable_finsetSum _ hAV) hRi.integrableOn, integral_finsetSum _ hAV]
    simp_rw [integral_sub (hAi _).integrableOn (hVi _).integrableOn, hAeq]
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ (f := fun k => ∫ r in Ioi (0 : ℝ), V k r),
      hVsum, zero_add]
  have hWabs (k : ℕ) (r : ℝ) : ‖W k r‖ = |exteriorAngularWeight f k r| :=
    Complex.norm_real _
  have hVbound : ‖∫ r in Ioi (0 : ℝ), V (n+1) r‖ ≤
      (‖c (n+1)‖ * ‖iteratedDeriv (n+1) P (-1)‖) * ∫ r, |exteriorAngularWeight f (n+1) r| := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by simp [V, hW0 _ hr])]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [V, norm_mul, hWabs, integral_const_mul]
  have hR' : ‖∫ r in Ioi (0 : ℝ), R r‖ ≤
      (‖c (n+1)‖ * B) * ∫ r, |exteriorAngularWeight f (n+1) r| := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by simp [R, hW0 _ hr])]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hRi.norm) hBi hRbound).trans_eq ?_)
    simp only [integral_const_mul, hWabs]
  let a := |p|^(n+2)
  have ha : 0 ≤ a := pow_nonneg (abs_nonneg _) _
  have hca : a * ‖c (n+1)‖ = 1 := by
    have h : ‖z‖ = |p| := by simp [z, Real.norm_eq_abs]
    simp only [a, c, norm_div, norm_pow, norm_neg, norm_one, one_pow, h,
      mul_one_div_cancel (pow_ne_zero _ (abs_ne_zero.mpr hp))]
  have hNorm := (norm_add_le ((∑ k ∈ Finset.range (n+2), exteriorAngularOutgoing f P p k) -
    ∫ r in Ioi (0 : ℝ), V (n+1) r) (∫ r in Ioi (0 : ℝ), R r)).trans
      (add_le_add_left (norm_sub_le _ _) _)
  rw [hRay]
  refine (mul_le_mul_of_nonneg_left (hNorm.trans
    (add_le_add (add_le_add (norm_sum_le _ _) hVbound) hR')) ha).trans ?_
  rw [mul_add, mul_add, Finset.mul_sum, ← mul_assoc a, ← mul_assoc a, ← mul_assoc a, hca, one_mul,
    ← mul_assoc a, hca, one_mul, add_assoc, ← add_mul]
  refine add_le_add (Finset.sum_le_sum fun k hk => ?_) le_rfl
  have hk' : k+1 ≤ n+2 := Finset.mem_range.mp hk
  simpa only [a, Nat.add_sub_of_le hk'] using
    exteriorAngularOutgoing_norm hf hc hs P hp k (n+2-(k+1))

end QG.Scalar.Laboratory
