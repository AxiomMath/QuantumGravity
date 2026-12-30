import QG.Scalar.BlackHoles.Records.Memory.Subadditive
import QG.Scalar.BlackHoles.Records.Memory.Reference

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H K L : Hilbert}

private theorem read_outer_of_spectral {ι : Type} [Fintype ι] (ρ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ)
    (hr : ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ) (i j : ι) :
    ρ.read (outer (b i) (b j)) = if i = j then (p i : ℂ) else 0 := by
  rw [hr, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      simp [outer, InnerProductSpace.rankOne_apply]
    · simp [outer, InnerProductSpace.rankOne_apply, b.inner_eq_ite, h, Ne.symm h]
  · intro k _ hk
    simp only [outer, InnerProductSpace.rankOne_apply, inner_smul_right, b.inner_eq_zero hk, mul_zero]
  · simp

private theorem entropy_eq_of_basis_entries {ι : Type} [Fintype ι] (ρ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : (∑ i, p i) = 1)
    (hr : ∀ i j, ρ.read (outer (b i) (b j)) = if i = j then (p i : ℂ) else 0) :
    entropy ρ = ∑ i, entropyWeight (p i) := by
  have hread (T : Op H) : ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
    have hexpand : T = ∑ j, ∑ i, ⟪b i, T (b j)⟫_ℂ • outer (b i) (b j) := by
      apply ContinuousLinearMap.ext
      intro x
      calc
        T x = T (∑ j, ⟪b j, x⟫_ℂ • b j) := by rw [b.sum_repr']
        _ = ∑ j, ⟪b j, x⟫_ℂ • T (b j) := by simp only [map_sum, map_smul]
        _ = _ := by
          simp only [sum_apply, smul_apply, outer, InnerProductSpace.rankOne_apply, smul_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [← b.sum_repr' (T (b j)), Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    change readFunctional ρ T = _
    conv_lhs => rw [hexpand]
    simp only [map_sum, map_smul, smul_eq_mul]
    change (∑ j, ∑ i, ⟪b i, T (b j)⟫_ℂ * ρ.read (outer (b i) (b j))) = _
    simp only [hr, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let e := Fintype.equivFin ι
  let : FiniteDimensional ℂ H.E := b.toBasis.finiteDimensional_of_finite
  have hs := entropy_spectral ρ (b.reindex e) (p ∘ e.symm) (fun i => hp (e.symm i))
    ((e.symm.sum_comp p).trans hm) (fun T => by
      simpa only [OrthonormalBasis.reindex_apply, Function.comp_apply] using
        (hread T).trans (e.symm.sum_comp (fun i => (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ)).symm)
  exact (entropyRead_unique (finiteEntropy ρ) hs).trans (e.symm.sum_comp (entropyWeight ∘ p))

private theorem entropyWeight_mul (p q : ℝ) :
    entropyWeight (p * q) = entropyWeight p * q + p * entropyWeight q := by
  by_cases hp : p = 0
  · simp [hp, entropyWeight]
  by_cases hq : q = 0
  · simp [hq, entropyWeight]
  rw [entropyWeight, Real.log_mul hp hq]
  unfold entropyWeight
  ring

/-- A product state's entropy on a split with finite legs is the sum of the leg entropies. -/
theorem entropy_product [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (J : Split H K L) {a : State H} {b : State K} {ρ : State L}
    (h : productState J a b ρ) : entropy ρ = entropy a + entropy b := by
  obtain ⟨u, p, hp, hpm, hpr⟩ := finiteSpectral a
  obtain ⟨v, q, hq, hqm, hqr⟩ := finiteSpectral b
  have hprod := entropy_eq_of_basis_entries ρ (productBasis J u v)
    (fun ij => p ij.1 * q ij.2) (fun ij => mul_nonneg (hp ij.1) (hq ij.2))
    (by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hqm, mul_one, hpm])
    (by
      rintro ⟨i, j⟩ ⟨k, l⟩
      rw [productBasis_apply, productBasis_apply, split_outer_product, h,
        read_outer_of_spectral a u p hpr, read_outer_of_spectral b v q hqr]
      by_cases hik : i = k <;> by_cases hjl : j = l <;>
        simp [Prod.ext_iff, hik, hjl, Complex.ofReal_mul])
  have ha := entropyRead_unique (finiteEntropy a) (entropy_spectral a u p hp hpm hpr)
  have hb := entropyRead_unique (finiteEntropy b) (entropy_spectral b v q hq hqm hqr)
  rw [hprod, ha, hb, Fintype.sum_prod_type]
  simp only [entropyWeight_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hqm, mul_one]
  rw [← Finset.sum_mul, hpm, one_mul]

theorem productState_marginals (J : Split H K L) {a : State H} {b : State K} {ρ : State L}
    (h : productState J a b ρ) : Reduced J.left.pull ρ a ∧ Reduced J.right.pull ρ b := by
  constructor
  · intro T
    simpa only [J.right.total, mul_one, readOne b] using (h T 1).symm
  · intro Y
    simpa only [J.left.total, one_mul, readOne a] using (h 1 Y).symm

/-- A maximally mixed state has entropy equal to the logarithm of the register dimension. -/
theorem entropy_maximallyMixed {α : Type} [Fintype α] {a : State (Register α)}
    (h : maximallyMixed a) : entropy a = Real.log (Fintype.card α) := by
  let b := EuclideanSpace.basisFun α ℂ
  have hn : Nonempty α := by
    by_contra! hEmpty
    have he := basisProb_sum a b
    simp at he
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let p : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  rw [entropy_eq_of_basis_entries a b p (fun _ => by dsimp [p]; positivity)
    (by simp [p, nsmul_eq_mul, hc]) (by
      intro i j
      change a.read (mu i j) = _
      simpa only [p, Complex.ofReal_inv, Complex.ofReal_natCast] using h i j)]
  simp only [p, entropyWeight, Real.log_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [neg_mul_neg, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

variable {ι β : Type} [Fintype ι] [Fintype β] [Nonempty ι]

/-- The normalized Choi output of a replacement channel is a product with a maximally mixed idle. -/
theorem replacement_choi_product (A : Channel (Register ι) (Register β))
    {a : State (Register β)} {σ : State (joint (Register β) ι)}
    (ha : Replacement A a) (hσ : Applies A (bellDensity ι) σ) :
    ∃ τ : State (Register ι), productState (idleSplit β ι) a τ σ ∧ maximallyMixed τ ∧
      Reduced (idleSplit β ι).left.pull σ a ∧ Reduced (idleSplit β ι).right.pull σ τ := by
  obtain ⟨τ, hτ, hmix⟩ := bellDensity_right_marginal ι
  have hp : productState (idleSplit β ι) a τ σ := by
    intro T Y
    rw [(appliesIffRead A _ _).mp hσ, (productAction_idle (ι := ι) A).2.2.2, ha T, map_smul,
      (idleSplit ι ι).left.total, smul_mul_assoc, one_mul, readScale, id_eq, ← hτ Y]
  exact ⟨τ, hp, hmix, productState_marginals (idleSplit β ι) hp⟩

theorem entropy_replacement_choi (A : Channel (Register ι) (Register β))
    {a : State (Register β)} {σ : State (joint (Register β) ι)}
    (ha : Replacement A a) (hσ : Applies A (bellDensity ι) σ) :
    entropy σ = entropy a + Real.log (Fintype.card ι) := by
  obtain ⟨τ, hp, hmix, _, _⟩ := replacement_choi_product A ha hσ
  rw [entropy_product (idleSplit β ι) hp, entropy_maximallyMixed hmix]

end QG.Scalar.Records
