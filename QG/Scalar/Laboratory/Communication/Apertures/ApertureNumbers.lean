import QG.Scalar.Laboratory.Communication.Apertures.ApertureConfidence

/-! The physical quadrature graphs control the occupation of an arbitrary
vector in the measured number columns. -/

noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ApertureNumbers

open ScalarModel Boson
open private graph_inner from QG.Boson.Propagation

variable {c : Constants} {x : Realized c} {w : Field x} {d : ℕ}

private theorem annihilation_column (A : OscFrame w (Fin d))
    (a : Fin d → ℕ) (k : Fin d) {v u z : x.H.E}
    (hq : Graph (w.Φ (A.q k)).operator v u)
    (hp : Graph (w.Φ (A.p k)).operator v z) :
    (A.V a).toContinuousLinearMap.adjoint ((Real.sqrt 2 : ℂ)⁻¹ • (u + Complex.I • z)) =
      (Real.sqrt ((a k : ℝ) + 1) : ℂ) •
        (A.V (changeNumber a k (a k + 1))).toContinuousLinearMap.adjoint v := by
  apply ext_inner_left ℂ
  intro t
  rw [ContinuousLinearMap.adjoint_inner_right]
  conv_rhs => rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  let plus := Real.sqrt ((a k : ℝ) + 1) • A.V (changeNumber a k (a k + 1)) t
  let minus := Real.sqrt (a k : ℝ) • A.V (changeNumber a k (a k - 1)) t
  have hg := A.numbers k a t
  change Graph (w.Φ (A.q k)).operator (A.V a t) ((Real.sqrt 2)⁻¹ • (plus + minus)) ∧
    Graph (w.Φ (A.p k)).operator (A.V a t) ((Complex.I / Real.sqrt 2) • (plus - minus)) at hg
  have hr : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hplus : ⟪A.V a t, (Real.sqrt 2 : ℂ)⁻¹ • (u + Complex.I • z)⟫_ℂ =
      ⟪plus, v⟫_ℂ := by
    simp only [inner_smul_right, inner_add_right]
    rw [← graph_inner _ hg.1 hq, ← graph_inner _ hg.2 hp]
    simp only [inner_smul_left, inner_add_left, inner_sub_left, ← Complex.coe_smul,
      map_div₀, map_inv₀, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_inv]
    field_simp
    linear_combination (⟪minus, v⟫_ℂ - ⟪plus, v⟫_ℂ) * Complex.I_sq - ⟪plus, v⟫_ℂ * hr
  change ⟪A.V a t, _⟫_ℂ = _ * ⟪A.V (changeNumber a k (a k + 1)) t, v⟫_ℂ
  simpa only [plus, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal] using hplus

private def positiveOccupation (k : Fin d) : (Fin d → ℕ) ≃ {a : Fin d → ℕ // 0 < a k} where
  toFun a := ⟨changeNumber a k (a k + 1), by simp [changeNumber]⟩
  invFun a := changeNumber a.val k (a.val k - 1)
  left_inv a := by
    funext i
    by_cases hi : i = k
    · subst i
      simp [changeNumber]
    · simp [changeNumber, hi]
  right_inv a := by
    apply Subtype.ext
    funext i
    by_cases hi : i = k
    · subst i
      simp [changeNumber, Nat.sub_add_cancel a.property]
    · simp [changeNumber, hi]

private theorem occupation_mode (A : OscFrame w (Fin d))
    (k : Fin d) {v u z : x.H.E}
    (hq : Graph (w.Φ (A.q k)).operator v u)
    (hp : Graph (w.Φ (A.p k)).operator v z) :
    (∑' a : Fin d → ℕ, ENNReal.ofReal ((a k : ℝ) *
      ‖(A.V a).toContinuousLinearMap.adjoint v‖ ^ 2)) ≤
      ENNReal.ofReal (‖u‖ ^ 2 + ‖z‖ ^ 2) := by
  let y := (Real.sqrt 2 : ℂ)⁻¹ • (u + Complex.I • z)
  let f (a : Fin d → ℕ) := ENNReal.ofReal ((a k : ℝ) *
    ‖(A.V a).toContinuousLinearMap.adjoint v‖ ^ 2)
  have hsum : (∑' a, f a) = ∑' a : {a : Fin d → ℕ // 0 < a k}, f a.val := by
    rw [show (∑' a : {a : Fin d → ℕ // 0 < a k}, f a.val) =
      ∑' a, Set.indicator {a | 0 < a k} f a from tsum_subtype _ _]
    apply tsum_congr
    intro a
    by_cases ha : 0 < a k
    · simp [Set.indicator_of_mem, ha]
    · simp [Set.indicator_of_notMem, f, Nat.eq_zero_of_not_pos ha]
  have hterm (a : Fin d → ℕ) :
      f (positiveOccupation k a).val = ENNReal.ofReal
        (‖(A.V a).toContinuousLinearMap.adjoint y‖ ^ 2) := by
    rw [annihilation_column A a k hq hp]
    change f (changeNumber a k (a k + 1)) = _
    simp only [f, changeNumber, Function.update_self, Nat.cast_add,
      Nat.cast_one, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity : 0 ≤ (a k : ℝ) + 1)]
  have hparseval := QG.Scalar.Laboratory.columnCoefficients_hasSum A.toColumns y
  change (∑' a, f a) ≤ _
  rw [hsum, ← (positiveOccupation k).tsum_eq (fun a => f a.val)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hparseval.summable,
    hparseval.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hb : ‖u + Complex.I • z‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖z‖ ^ 2) := by
    have ht : ‖u + Complex.I • z‖ ≤ ‖u‖ + ‖z‖ := by
      simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le u (Complex.I • z)
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
      (by nlinarith [sq_nonneg (‖u‖ - ‖z‖)])
  simp only [y, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- The sum of the physical occupations is bounded by the squared graph
outputs of the two physical quadratures in each mode. -/
theorem occupation_le_quadratures (A : OscFrame w (Fin d)) (v : x.H.E)
    (u z : Fin d → x.H.E)
    (hq : ∀ k, Graph (w.Φ (A.q k)).operator v (u k))
    (hp : ∀ k, Graph (w.Φ (A.p k)).operator v (z k)) :
    (∑' a : Fin d → ℕ, ENNReal.ofReal ((∑ k, (a k : ℝ)) *
      ‖(A.V a).toContinuousLinearMap.adjoint v‖ ^ 2)) ≤
      ∑ k, ENNReal.ofReal (‖u k‖ ^ 2 + ‖z k‖ ^ 2) := by
  have hs (a : Fin d → ℕ) :
      ENNReal.ofReal ((∑ k, (a k : ℝ)) * ‖(A.V a).toContinuousLinearMap.adjoint v‖ ^ 2) =
        ∑ k, ENNReal.ofReal ((a k : ℝ) * ‖(A.V a).toContinuousLinearMap.adjoint v‖ ^ 2) := by
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp_rw [hs]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact Finset.sum_le_sum fun k _ => occupation_mode A k (hq k) (hp k)

end QG.Scalar.Measurements.Laboratory.ApertureNumbers
