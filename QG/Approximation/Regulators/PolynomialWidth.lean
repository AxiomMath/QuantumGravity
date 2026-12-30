import QG.Approximation.Regulators.EntryOrder
import QG.Approximation.Symbols.SymbolCoordinates

/-! For each fixed degree, use all possible monomials to obtain one matrix width. The norm estimate uses the half-degree, independently of this width. -/

noncomputable section
open Filter Finset MvPolynomial
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator QG.Spectral

variable {H : Hilbert} {n k : ℕ} {hbar L : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem polynomial_width (d : ℕ) :
    ∃ w, ∀ P : PhasePoly n, P.totalDegree ≤ d →
      ∀ i j, weylEntry hh U P i j ≠ 0 → Shift w i j := by
  classical
  let t : Variable n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => d
  let s := Finset.Icc 0 t
  have hex (m : Variable n →₀ ℕ) : ∃ w, ∀ i j, weylEntry hh U (monomial m 1) i j ≠ 0 →
      Shift w i j := by
    obtain ⟨w,_,_,hf⟩ :=
      (SymbolFamily.const (X := Unit) (monomial m 1)).jordan hh U (a := 0) le_rfl
    refine ⟨w,fun i j he => ?_⟩
    let f := fun _ : Occupation n => (1:ℝ)
    have ht := hf () 0 1 one_pos f (by simp) (by simp [f,growth]) i j
    apply (ht.support ?_).1
    unfold f
    rw [weight_one]
    exact he
  choose w hw using hex
  refine ⟨s.sup w,fun P hd i j hij => ?_⟩
  have he : P = ∑ m ∈ P.support, P.coeff m • (monomial m 1 : PhasePoly n) := by
    simp only [smul_monomial,smul_eq_mul,mul_one]
    exact as_sum _
  by_contra h
  apply hij
  conv_lhs => rw [he]
  rw [weylEntry,map_sum,coreEntry_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [map_smul,coreEntry_smul]
  apply mul_eq_zero_of_right
  by_contra hn
  refine h ((hw m i j hn).mono (le_sup (f := w) (mem_Icc.mpr ⟨fun _ => Nat.zero_le _,
    fun z => ?_⟩)))
  change m z ≤ d
  exact (le_degreeOf_of_mem_support z hm).trans ((degreeOf_le_totalDegree _ z).trans hd)

theorem column_order {T : CoreOp n} (h :
    ∀ p, ‖core hh U (T p)‖ ≤ L * ‖core hh U (weight hh U (powerWeight k) p)‖) (i j) :
    ‖coreEntry hh U T i j‖ ≤ L * shiftLevel j ^ k := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(unitPoly_orthonormal hh U).norm_eq_one,one_mul]
  refine (h _).trans_eq ?_
  rw [weight_unitPoly,map_smul,norm_smul,(unitPoly_orthonormal hh U).norm_eq_one,
    mul_one,Complex.norm_real,Real.norm_of_nonneg (powerWeight_pos _ _).le]
  rfl

theorem list_order (k : ℕ) (hL : 0 ≤ L) :
    ∃ w C, 0 ≤ C ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ 2*k) → coeffNorm q ≤ L →
      EntryOrder w k C (coreEntry hh U (polyQuant hbar q)) := by
  obtain ⟨w,hw⟩ := polynomial_width hh U (2*k)
  obtain ⟨K,hK,hf⟩ := polyQuant_norm_bound hh U k
  refine ⟨w,K*L,by positivity,fun q hd hq => ⟨by positivity,?_,?_⟩⟩
  · rw [polyQuant_eq_weyl]
    exact hw _ (symbol_degree hd)
  intro i j
  exact (column_order hh U (hf q hd) i j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hK.le)
      (pow_nonneg (shiftLevel_pos _).le _))

end QG.Approximation
