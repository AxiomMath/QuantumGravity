import QG.Oscillator.Covariance
import QG.Oscillator.Modes

/-! Coefficient preservation in a canonical plane and real symbol lists of controlled degree. -/

noncomputable section

open MvPolynomial
open scoped Pointwise ComplexConjugate

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private def pairDegree (i : Fin n) (m : Variable n →₀ ℕ) : ℕ :=
  m (.inl i) + m (.inr i)

private theorem pairDegree_add (i : Fin n) (m r : Variable n →₀ ℕ) :
    pairDegree i (m + r) = pairDegree i m + pairDegree i r := by
  simp only [pairDegree, Finsupp.add_apply]
  omega

private theorem pairDegree_mul {i : Fin n} {P Q : PhasePoly n} {d e : ℕ}
    (hP : ∀ m ∈ P.support, d ≤ pairDegree i m)
    (hQ : ∀ m ∈ Q.support, e ≤ pairDegree i m)
    {m : Variable n →₀ ℕ} (hm : m ∈ (P * Q).support) :
    d + e ≤ pairDegree i m := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul P Q hm)
  rw [pairDegree_add]
  exact Nat.add_le_add (hP a ha) (hQ b hb)

private theorem pairDegree_radius (i : Fin n) (m : Variable n →₀ ℕ)
    (hm : m ∈ (modeRadius hbar i).support) :
    2 ≤ pairDegree i m := by
  classical
  by_contra! h
  have hq : Finsupp.single (Sum.inl i : Variable n) 2 ≠ m := by
    rintro rfl
    simp [pairDegree] at h
  have hp : Finsupp.single (Sum.inr i : Variable n) 2 ≠ m := by
    rintro rfl
    simp [pairDegree] at h
  apply mem_support_iff.mp hm
  simp [modeRadius, X_pow_eq_monomial, coeff_monomial, hq, hp]

private theorem pairDegree_radius_pow (i : Fin n) (k : ℕ) (m : Variable n →₀ ℕ)
    (hm : m ∈ (modeRadius hbar i ^ k).support) :
    2 * k ≤ pairDegree i m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hm
    have h := pairDegree_mul ih (pairDegree_radius (hbar := hbar) i) hm
    omega

/-- A multiple of the required radius power cannot change a coefficient of pair degree at most
the specified order, even when the monomial involves variables in other modes. -/
theorem pair_coeff_eq {P Q : PhasePoly n} {i : Fin n} {J : ℕ}
    (h : modeRadius hbar i ^ (J + 1) ∣ P - Q)
    (m : Variable n →₀ ℕ) (hm : m (.inl i) + m (.inr i) ≤ J) :
    P.coeff m = Q.coeff m := by
  obtain ⟨R, hR⟩ := h
  have hz : (P - Q).coeff m = 0 := by
    rw [hR]
    refine notMem_support_iff.mp fun hmem => ?_
    have hlow := pairDegree_mul (pairDegree_radius_pow (hbar := hbar) i (J + 1))
      (fun b _ => Nat.zero_le (pairDegree i b)) hmem
    change pairDegree i m ≤ J at hm
    omega
  simpa [sub_eq_zero] using hz

private theorem prod_X_of_exponents (m : Variable n →₀ ℕ) :
    ((m.toMultiset.toList.map X).prod : PhasePoly n) = m.prod fun v k => X v ^ k := by
  classical
  rw [Multiset.prod_map_toList]
  induction m using Finsupp.induction with
  | zero => simp [Finsupp.toMultiset_zero]
  | single_add v k m _ _ ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.toMultiset_single, ← Multiset.coe_mapAddMonoidHom, map_nsmul,
      Multiset.prod_nsmul, Multiset.coe_mapAddMonoidHom, Multiset.map_singleton,
      Multiset.prod_singleton, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun a e => (X a : PhasePoly n) ^ e) (pow_zero _)]

/-- A phase polynomial with real coefficients has a real symbol list with each word's length
bounded by the polynomial's total degree. -/
theorem symbol_list_of_conjSymbol_eq (P : PhasePoly n) (h : conjSymbol P = P) :
    ∃ q : SymbolPoly n, Geometry.symbol q = P ∧ ∀ a ∈ q, a.2.length ≤ P.totalDegree := by
  classical
  have hreal (m : Variable n →₀ ℕ) : ((P.coeff m).re : ℂ) = P.coeff m := by
    apply Complex.conj_eq_iff_re.mp
    simpa only [conjSymbol, coeff_map] using congrArg (fun S : PhasePoly n => S.coeff m) h
  let term (m : Variable n →₀ ℕ) : ℝ × List (Variable n) := ((P.coeff m).re, m.toMultiset.toList)
  refine ⟨P.support.toList.map term, ?_, ?_⟩
  · unfold Geometry.symbol
    rw [List.map_map, Finset.sum_map_toList]
    calc
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) := by
        apply Finset.sum_congr rfl
        intro m _
        simp only [Function.comp_apply, term, hreal, prod_X_of_exponents, ← monomial_eq]
      _ = P := P.support_sum_monomial_coeff
  · intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    rw [show (term m).2 = m.toMultiset.toList from rfl, Multiset.length_toList, Finsupp.card_toMultiset]
    exact le_totalDegree (Finset.mem_toList.mp hm)

end QG.Oscillator
