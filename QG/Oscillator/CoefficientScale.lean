import QG.Oscillator.PartialJets
import QG.Oscillator.Relative
import QG.Oscillator.Family

/-! Coefficient continuity controls the relative operator error on
the common number graph, regardless of the representing list. -/
noncomputable section

namespace QG.Oscillator

open ScalarModel MvPolynomial

variable {H : Hilbert} {n : ℕ} {hbar : ℝ}

private theorem symbol_totalDegree_of_length {J : ℕ} (q : SymbolPoly n)
    (h : ∀ a ∈ q, a.2.length ≤ J) : (QG.Geometry.symbol q).totalDegree ≤ J := by
  induction q with
  | nil => simp [QG.Geometry.symbol]
  | cons a q ih =>
    change (C (a.1 : ℂ) * (a.2.map X).prod + QG.Geometry.symbol q).totalDegree ≤ J
    have hword : ((a.2.map X).prod : PhasePoly n).totalDegree ≤ a.2.length := by
      refine (totalDegree_list_prod _).trans_eq ?_
      simp [List.map_map, Function.comp_def]
    have hterm : (C (a.1 : ℂ) * (a.2.map X).prod : PhasePoly n).totalDegree ≤ J := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hword.trans (h a (List.mem_cons_self))
    exact (totalDegree_add _ _).trans (max_le hterm (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Changes in a continuous symbol family are controlled by its coefficient differences. -/
theorem coefficient_scale (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (j : ℕ)
    {X : Type*} [TopologicalSpace X] (q : X → SymbolPoly n)
    (hdeg : ∀ x, ∀ a ∈ q x, a.2.length ≤ 2 * j)
    (hc : SymbolFamily (fun x => QG.Geometry.symbol (q x))) :
    ∃ D : X × X → ℝ, Continuous D ∧ (∀ x, D (x, x) = 0) ∧ (∀ x y, 0 ≤ D (x, y)) ∧
      ∀ x y p, ‖core hh U (polyQuant hbar (q x) p) - core hh U (polyQuant hbar (q y) p)‖ ≤
        D (x, y) * ‖core hh U (weight hh U (powerWeight j) p)‖ := by
  classical
  let P (x : X) := QG.Geometry.symbol (q x)
  let top : Variable n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 2 * j
  let s := (Finset.Icc 0 top).filter (fun m => m.sum (fun _ e => e) ≤ 2 * j)
  have hpdeg (x : X) : (P x).totalDegree ≤ 2 * j := symbol_totalDegree_of_length (q x) (hdeg x)
  have hs (x : X) : (P x).support ⊆ s := by
    intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨fun _ => Nat.zero_le _, fun i => ?_⟩,
      (le_totalDegree hm).trans (hpdeg x)⟩
    change m i ≤ 2 * j
    exact (le_degreeOf_of_mem_support i hm).trans ((degreeOf_le_totalDegree _ i).trans (hpdeg x))
  have hexp (x : X) : P x = ∑ m ∈ s, (P x).coeff m • (monomial m 1 : PhasePoly n) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
    exact (as_sum (P x)).trans (Finset.sum_subset (hs x) fun m _ hm => by
      rw [notMem_support_iff.mp hm, map_zero])
  have hlist (m : Variable n →₀ ℕ) :=
    symbol_list_of_conjSymbol_eq (monomial m 1 : PhasePoly n) (by simp [conjSymbol])
  choose l hl hlen using hlist
  obtain ⟨K, hK, hQ⟩ := polyQuant_norm_bound hh U j
  let cost (m : Variable n →₀ ℕ) := K * coeffNorm (l m)
  have hmono (m : Variable n →₀ ℕ) (hm : m ∈ s) (p : CorePoly n) :
      ‖core hh U (weyl hbar (monomial m 1) p)‖ ≤
        cost m * ‖core hh U (weight hh U (powerWeight j) p)‖ := by
    have hmd : (monomial m 1 : PhasePoly n).totalDegree ≤ 2 * j := by
      rw [totalDegree_monomial _ one_ne_zero]
      exact (Finset.mem_filter.mp hm).2
    have hb := hQ (l m) (fun a ha => (hlen m a ha).trans hmd) p
    rwa [polyQuant_eq_weyl, hl m] at hb
  let D (z : X × X) := ∑ m ∈ s, cost m * ‖(P z.1).coeff m - (P z.2).coeff m‖
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · apply continuous_finsetSum s
    intro m _
    have hm := hc.coeff m
    exact continuous_const.mul (((hm.comp continuous_fst).sub (hm.comp continuous_snd)).norm)
  · intro x
    simp [D]
  · intro x y
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg hK.le (coeffNorm_nonneg _)) (norm_nonneg _)
  · intro x y p
    let z (m : Variable n →₀ ℕ) := core hh U (weyl hbar (monomial m 1) p)
    have hex (x : X) : core hh U (polyQuant hbar (q x) p) = ∑ m ∈ s, (P x).coeff m • z m := by
      rw [polyQuant_eq_weyl]
      change core hh U (weyl hbar (P x) p) = _
      conv_lhs => rw [hexp x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, z]
    rw [hex x, hex y, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    calc
      _ ≤ ∑ m ∈ s, ‖((P x).coeff m - (P y).coeff m) • z m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ s,
          (cost m * ‖(P x).coeff m - (P y).coeff m‖) * ‖core hh U (weight hh U (powerWeight j) p)‖ := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_left (hmono m hm p) (norm_nonneg _)).trans_eq (by ring)
      _ = _ := (Finset.sum_mul _ _ _).symm

end QG.Oscillator
