import QG.Scalar.Laboratory.Communication.Probes.PlanePrice
import QG.Scalar.Laboratory.Controls.LabOrdinarySpectator

/-! The graph of the normalized raising–lowering composition reads the
original axis occupation, with the original spectator multiplicity. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory.PlaneNumber

open ScalarModel Recognition Canonical.InstalledSupply PlanePrice
open private graph_inner from QG.Boson.Propagation
open private labQuadratureQ labQuadratureP labQuadrature_raise labNumber_pred
  from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator

private theorem combination_inner {H : Hilbert} {Q P : Spectrum H}
    {u qu pu v qv pv : H.E} (hq : Graph Q.operator u qu) (hp : Graph P.operator u pu)
    (hq' : Graph Q.operator v qv) (hp' : Graph P.operator v pv) (σ : ℂ) :
    ⟪combine σ qu pu, v⟫_ℂ = ⟪u, combine (star σ) qv pv⟫_ℂ := by
  simp only [combine, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, Complex.conj_ofReal, graph_inner Q hq hq', graph_inner P hp hp']
  rfl

variable {c : Constants} {x : Realized c} {ι : Type}

private theorem normalize (v : x.H.E) :
    (Real.sqrt 2)⁻¹ • ((2 / Real.sqrt 2 : ℂ) • v) = v := by
  have hs : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : (↑(Real.sqrt 2) : ℂ)⁻¹ * (2 / ↑(Real.sqrt 2)) = 1 := by
    field_simp
    linear_combination -hsq
  rw [← Complex.coe_smul, Complex.ofReal_inv, smul_smul, he, one_smul]

private theorem combine_raise (u v : x.H.E) :
    combine (-Complex.I) (labQuadratureQ u v) (labQuadratureP u v) = u := by
  rw [combine, neg_smul, ← sub_eq_add_neg, labQuadrature_raise]
  exact normalize u

private theorem combine_lower (u v : x.H.E) :
    combine Complex.I (labQuadratureQ u v) (labQuadratureP u v) = v := by
  have hQ : labQuadratureQ u v = labQuadratureQ v u := by rw [labQuadratureQ, labQuadratureQ, add_comm]
  have hP : labQuadratureP u v = -labQuadratureP v u := by
    simp only [labQuadratureP, ← smul_neg, neg_sub]
  rw [combine, hQ, hP, smul_neg, ← sub_eq_add_neg, labQuadrature_raise]
  exact normalize v

variable (D : Columns x.H (ι → ℕ)) {Q P : ι → Spectrum x.H}

theorem number_coefficient (i : ι)
    (hL : ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    {v qv pv qu pu : x.H.E}
    (hq₁ : Graph (Q i).operator v qv) (hp₁ : Graph (P i).operator v pv)
    (hq₂ : Graph (Q i).operator (combine Complex.I qv pv) qu)
    (hp₂ : Graph (P i).operator (combine Complex.I qv pv) pu) (a : ι → ℕ) :
    (D.V a).toContinuousLinearMap.adjoint (combine (-Complex.I) qu pu) =
      (a i : ℝ) • (D.V a).toContinuousLinearMap.adjoint v := by
  apply ext_inner_left ℂ
  intro u
  let V := (D.V a).toContinuousLinearMap
  change ⟪u, V.adjoint (combine (-Complex.I) qu pu)⟫_ℂ =
    ⟪u, (a i : ℝ) • V.adjoint v⟫_ℂ
  rw [V.adjoint_inner_right, ← Complex.coe_smul, inner_smul_right, V.adjoint_inner_right]
  let up (b : ι → ℕ) := Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u
  let down (b : ι → ℕ) := Real.sqrt (b i : ℝ) • D.V (changeNumber b i (b i - 1)) u
  have hCol (b : ι → ℕ) :
      Graph (Q i).operator (D.V b u) (labQuadratureQ (up b) (down b)) ∧
      Graph (P i).operator (D.V b u) (labQuadratureP (up b) (down b)) := hL b u
  have hFirst : ⟪D.V a u, combine (-Complex.I) qu pu⟫_ℂ =
      ⟪down a, combine Complex.I qv pv⟫_ℂ := by
    simpa only [combine_lower, Complex.star_def, Complex.conj_I] using
      (combination_inner (hCol a).1 (hCol a).2 hq₂ hp₂ Complex.I).symm
  change ⟪D.V a u, combine (-Complex.I) qu pu⟫_ℂ = ((a i : ℝ) : ℂ) * ⟪D.V a u, v⟫_ℂ
  rw [hFirst]
  by_cases ha : a i = 0
  · simp only [down, ha, Nat.cast_zero, Real.sqrt_zero, zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul]
  · let b := changeNumber a i (a i - 1)
    have hSecond : ⟪D.V b u, combine Complex.I qv pv⟫_ℂ = ⟪up b, v⟫_ℂ := by
      simpa only [combine_raise, star_neg, Complex.star_def, Complex.conj_I, neg_neg] using
        (combination_inner (hCol b).1 (hCol b).2 hq₁ hp₁ (-Complex.I)).symm
    have hb : b i + 1 = a i := by
      simp only [b, changeNumber, Function.update_self]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)
    have hb' : (b i : ℝ) + 1 = a i := by exact_mod_cast hb
    have hSq : (↑(Real.sqrt (a i : ℝ)) : ℂ) ^ 2 = (a i : ℝ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (a i : ℝ))
    change ⟪Real.sqrt (a i : ℝ) • D.V b u, combine Complex.I qv pv⟫_ℂ = _
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, hSecond]
    unfold up
    rw [labNumber_pred (Nat.pos_of_ne_zero ha)]
    rw [hb', ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, ← mul_assoc, ← pow_two, hSq]

variable [Fintype ι] {E : Spectrum x.H}

/-- The coefficient multiplier of one application is one plus the sum
of the axis occupations. Each axis uses two priced field applications. -/
theorem one_price (hE : E.nonnegative)
    (hL : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (hQ : FieldOrders E Q) (hP : FieldOrders E P) (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ v b, E.graphBound n v b → ∃ z, E.graphBound m z (C*b) ∧
        ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
          (1 + ∑ i, (a i : ℝ)) • (D.V a).toContinuousLinearMap.adjoint v := by
  obtain ⟨k, hk, A, hA, hRaise⟩ := combination_prices hE hQ hP m
  obtain ⟨n, hn, B, hB, hLower⟩ := combination_prices hE hQ hP k
  have hAB : 0 ≤ A*B := mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hB)
  refine ⟨n, hk.trans hn, 1 + (Fintype.card ι : ℝ) * (A*B), le_add_of_nonneg_right (by positivity), ?_⟩
  intro v b hv
  have hAxis (i : ι) : ∃ z, E.graphBound m z ((A*B)*b) ∧
      ∀ a, (D.V a).toContinuousLinearMap.adjoint z =
        (a i : ℝ) • (D.V a).toContinuousLinearMap.adjoint v := by
    obtain ⟨qv, pv, hqv, hpv, h₁⟩ := hLower i v b hv
    obtain ⟨qu, pu, hqu, hpu, h₂⟩ := hRaise i (combine Complex.I qv pv) _ (h₁ _ Complex.norm_I)
    refine ⟨combine (-Complex.I) qu pu, ?_, number_coefficient D i (hL i) hqv hpv hqu hpu⟩
    simpa only [mul_assoc, norm_neg, Complex.norm_I] using h₂ (-Complex.I) (by rw [norm_neg, Complex.norm_I])
  choose z hz hCoeff using hAxis
  refine ⟨v + ∑ i, z i, ?_, ?_⟩
  · have hsum := bound_sum Finset.univ z (fun _ => (A*B)*b) (fun i _ => hz i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, one_mul, mul_assoc] using
      bound_add (bound_lower hE (hk.trans hn) hv) hsum
  · intro a
    simp only [map_add, map_sum, hCoeff, add_smul, one_smul, Finset.sum_smul]

end QG.Scalar.Measurements.Laboratory.PlaneNumber
