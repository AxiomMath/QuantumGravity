import QG.Scalar.BlackHoles.Records.Histories.Smoothing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Order.Interval.Set.Infinite

/-! Positive-frequency support, normalization, and independence of detuned guides. -/

noncomputable section
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory Set

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

private theorem detuned_contDiff (L : Route t) (u : t.Port) (q : ℝ) (n m : ℕ) :
    ContDiff ℝ m (detuned L u q n) := by
  have hreal : ContDiff ℝ m Complex.ofReal := Complex.ofRealCLM.contDiff
  have hcis : ContDiff ℝ m cis := (contDiff_const.mul hreal).cexp
  have harg : ContDiff ℝ m (fun k : ℝ => guideWidth d R * (k - price t u)) := by fun_prop
  have hg := hreal.comp ((L.guide.1 m).comp harg)
  have hpoly := (hreal.sub (contDiff_const (c := (price t u : ℂ)))).pow n
  exact ((hpoly.mul contDiff_const).mul hg).mul (hcis.comp (by fun_prop))

private theorem detuned_width_pos (hR : 0 < R) : 0 < guideWidth d R :=
  Real.rpow_pos_of_pos hR _

private theorem detuned_lower_endpoint (u : t.Port) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) :
    1 / guideWidth d R < price t u := by
  have hj : (1 : ℝ) ≤ t.freq u := by
    exact_mod_cast (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hprice : gap d R ≤ price t u := by
    simpa only [price, massLevel, one_mul] using mul_le_mul_of_nonneg_right hj hg.le
  exact ((div_lt_iff₀ (detuned_width_pos (d := d) hR)).mpr
    (by simpa only [mul_comm] using hgap)).trans_le hprice

/-- The detuned guides are smooth and compactly supported at positive frequencies. -/
theorem detuned_positiveBand (L : Route t) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (q : ℝ) (n : ℕ) :
    positiveBand (detuned L u q n) := by
  let W := guideWidth d R
  have hW : 0 < W := detuned_width_pos hR
  have hz (k : ℝ) (hk : L.g (W * (k - price t u)) = 0) : detuned L u q n k = 0 := by
    simp [detuned, show L.g (guideWidth d R * (k - price t u)) = 0 from hk]
  refine ⟨detuned_contDiff L u q n, guide_support (L := L) hW hz, ?_⟩
  have hsub : tsupport (detuned L u q n) ⊆
      tsupport (fun k => L.g (W * (k - price t u))) := by
    refine closure_mono ?_
    exact fun k hk hzero => hk (hz k hzero)
  intro k hk
  have hcont : Continuous (fun k : ℝ => W * (k - price t u)) := by fun_prop
  have hband := L.guide.2.2.2 (tsupport_comp_subset_preimage L.g hcont (hsub hk))
  have hleft : -(1 / W) < k - price t u := by
    rw [← neg_div, div_lt_iff₀ hW]
    exact by simpa only [mul_comm] using hband.1
  have hprice : 1 / W < price t u := detuned_lower_endpoint u hR hgap
  change 0 < k
  linarith

/-- The zeroth detuned guide has unit norm for the positive-frequency Gram form. -/
theorem detuned_zero_waveGram (L : Route t) (hR : 0 < R)
    (hgap : 1 < guideWidth d R * gap d R) (u : t.Port) (q : ℝ) :
    waveGram (detuned L u q 0) (detuned L u q 0) = 1 := by
  let W := guideWidth d R
  let p := price t u
  let f := detuned L u q 0
  let g₂ := fun y : ℝ => L.g y ^ 2
  have hW : 0 < W := detuned_width_pos hR
  have hpoint (k : ℝ) : conj (f k) * f k = ((W * g₂ (W * (k - p)) : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    simp only [f, W, p, g₂, detuned, pow_zero, one_mul, norm_mul, cis,
      Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [← Complex.ofReal_pow]
    congr 1
    rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt hW.le]
  have hzero (k : ℝ) (hk : k ∉ Ioi (0 : ℝ)) : conj (f k) * f k = 0 := by
    have hf : f k = 0 := image_eq_zero_of_notMem_tsupport fun ks =>
      hk ((detuned_positiveBand L hR hgap u q 0).2.2 ks)
    rw [hf, mul_zero]
  have hmass : (∫ y, g₂ y) = 1 := L.guide.2.2.1
  change (∫ k in Ioi (0 : ℝ), conj (f k) * f k) = 1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simp only [hpoint]
  rw [integral_complex_ofReal, integral_const_mul]
  have htranslate :
      (∫ k : ℝ, g₂ (W * (k - p))) = ∫ k : ℝ, g₂ (W * k) := by
    simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun k => g₂ (W * k)) (-p)
  rw [htranslate, Measure.integral_comp_mul_left, hmass, abs_of_pos (inv_pos.mpr hW),
    smul_eq_mul, mul_one, mul_inv_cancel₀ hW.ne', Complex.ofReal_one]

private theorem detuned_zero_nonzero (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    ∃ k, detuned L u q 0 k ≠ 0 := by
  have hex : ∃ y, L.g y ≠ 0 := by
    by_contra! hz
    have hm := L.guide.2.2.1
    simp [hz] at hm
  obtain ⟨y, hy⟩ := hex
  let W := guideWidth d R
  let p := price t u
  have hW : 0 < W := detuned_width_pos hR
  have hy' : W * (y / W + p - p) = y := by
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hW.ne']
  refine ⟨y / W + p, ?_⟩
  unfold detuned
  simp only [pow_zero, one_mul, ← show W = guideWidth d R from rfl,
    ← show p = price t u from rfl, hy']
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hW).ne')
    (by exact_mod_cast hy)) (Complex.exp_ne_zero _)

/-- Every finite initial set of detuned guides is linearly independent. -/
theorem detuned_linearIndependent (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) {m : ℕ} :
    LinearIndependent ℂ (fun n : Fin m => detuned L u q n.val) := by
  let f := detuned L u q 0
  let p := price t u
  obtain ⟨k₀, hk₀⟩ := detuned_zero_nonzero L hR u q
  have hopen : IsOpen {k | f k ≠ 0} :=
    isOpen_ne_fun (detuned_contDiff L u q 0 0).continuous continuous_const
  obtain ⟨a, b, hcenter, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds hk₀)
  have hab : a < b := hcenter.1.trans hcenter.2
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let P : Polynomial ℂ := ∑ j : Fin m, Polynomial.monomial j.val (c j)
  have hfactor (j : Fin m) (k : ℝ) :
      detuned L u q j.val k = ((k - p : ℝ) : ℂ) ^ j.val * f k := by
    simp only [f, p, detuned, Complex.ofReal_sub, pow_zero, one_mul]
    ring
  have hroot (k : ℝ) (hk : k ∈ Ioo a b) : P.IsRoot ((k - p : ℝ) : ℂ) := by
    have he := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    simp only [hfactor, ← mul_assoc, ← Finset.sum_mul] at he
    have hval := (mul_eq_zero.mp he).resolve_right (hsub hk)
    simpa only [Polynomial.IsRoot, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using hval
  have hinj : InjOn (fun k : ℝ => ((k - p : ℝ) : ℂ)) (Ioo a b) := by
    intro x _ y _ hxy
    have he := Complex.ofReal_injective hxy
    linarith
  have hz : P = 0 := P.eq_zero_of_infinite_isRoot <|
    ((Ioo_infinite hab).image hinj).mono (by
      rintro _ ⟨k, hk, rfl⟩
      exact hroot k hk)
  have hcoeff : P.coeff i.val = c i := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ← Fin.ext_iff,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hz, Polynomial.coeff_zero] at hcoeff
  exact hcoeff.symm

end QG.Scalar.Records
