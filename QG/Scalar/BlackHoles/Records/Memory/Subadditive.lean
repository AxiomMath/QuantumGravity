import QG.Scalar.BlackHoles.Records.Memory.Entropy
import QG.Scalar.BlackHoles.Records.Memory.Tensor

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

variable {H K L : Hilbert} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem pair_mem_basis_span (J : Split H K L) (S : Submodule ℂ L.E)
    (a : OrthonormalBasis ι ℂ H.E) (y : K.E) (h : ∀ i, J.pair (a i) y ∈ S)
    (x : H.E) : J.pair x y ∈ S := by
  change pairWith J y x ∈ S
  rw [← a.sum_repr x, map_sum]
  exact S.sum_mem fun i _ => by rw [map_smul]; exact S.smul_mem _ (h i)

/-- The product basis on the actual carrier of a supplied split. -/
def productBasis (J : Split H K L) (a : OrthonormalBasis ι ℂ H.E)
    (b : OrthonormalBasis κ ℂ K.E) : OrthonormalBasis (ι × κ) ℂ L.E := by
  let v (p : ι × κ) := J.pair (a p.1) (b p.2)
  refine OrthonormalBasis.mk (v := v) ?_ ?_
  · rw [orthonormal_iff_ite]
    intro p q
    simp only [v]
    rw [J.inner, a.inner_eq_ite, b.inner_eq_ite]
    by_cases h : p.1 = q.1 <;> simp [Prod.ext_iff, h]
  · let S := Submodule.span ℂ (Set.range v)
    have hd : Dense (S : Set L.E) := by
      apply J.full.mono
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      refine pair_mem_basis_span J S a y (fun i => ?_) x
      refine pair_mem_basis_span (swapLegs J) S b (a i) (fun j => ?_) y
      exact Submodule.subset_span ⟨(i, j), rfl⟩
    let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
    intro x _
    have hx := hd x
    rwa [(Submodule.closed_of_finiteDimensional S).closure_eq] at hx

@[simp] theorem productBasis_apply (J : Split H K L) (a : OrthonormalBasis ι ℂ H.E)
    (b : OrthonormalBasis κ ℂ K.E) (p : ι × κ) :
    productBasis J a b p = J.pair (a p.1) (b p.2) := by
  simp [productBasis]

omit [Fintype ι] [Fintype κ] in
theorem split_outer_product (J : Split H K L) (x x' : H.E) (y y' : K.E) :
    outer (J.pair x y) (J.pair x' y') =
      J.left.pull (outer x x') * J.right.pull (outer y y') := by
  apply onTotal (pairTotal J)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, J.second, J.first, outer, InnerProductSpace.rankOne_apply, J.inner]
  let c := ⟪x', u⟫_ℂ
  let d := ⟪y', v⟫_ℂ
  change (c * d) • J.pair x y = J.pair (c • x) (d • y)
  symm
  calc
    _ = c • J.pair x (d • y) := map_smul (pairWith J (d • y)) c x
    _ = c • (d • J.pair x y) :=
      congrArg (c • ·) (map_smul (pairWith (swapLegs J) x) d y)
    _ = _ := smul_smul c d (J.pair x y)

private theorem sum_basis_outer (a : OrthonormalBasis ι ℂ H.E) :
    (∑ i, outer (a i) (a i)) = (1 : Op H) := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [sum_apply, outer, InnerProductSpace.rankOne_apply, one_apply_eq_self] using
    a.sum_repr' x

theorem productBasis_prob_left (J : Split H K L) (a : OrthonormalBasis ι ℂ H.E)
    (b : OrthonormalBasis κ ℂ K.E) {ρ : State L} {σ : State H}
    (h : Reduced J.left.pull ρ σ) (i : ι) :
    ∑ j, basisProb ρ (productBasis J a b) (i, j) = basisProb σ a i := by
  simp only [basisProb, productBasis_apply, split_outer_product]
  change (∑ j, (readFunctional ρ
    (J.left.pull (outer (a i) (a i)) * J.right.pull (outer (b j) (b j)))).re) = _
  rw [← Complex.re_sum, ← map_sum, ← Finset.mul_sum, ← map_sum,
    sum_basis_outer, J.right.total, mul_one]
  exact congrArg Complex.re (h (outer (a i) (a i))).symm

theorem productBasis_prob_right (J : Split H K L) (a : OrthonormalBasis ι ℂ H.E)
    (b : OrthonormalBasis κ ℂ K.E) {ρ : State L} {τ : State K}
    (h : Reduced J.right.pull ρ τ) (j : κ) :
    ∑ i, basisProb ρ (productBasis J a b) (i, j) = basisProb τ b j := by
  simp only [basisProb, productBasis_apply, split_outer_product]
  change (∑ i, (readFunctional ρ
    (J.left.pull (outer (a i) (a i)) * J.right.pull (outer (b j) (b j)))).re) = _
  rw [← Complex.re_sum, ← map_sum, ← Finset.sum_mul, ← map_sum,
    sum_basis_outer, J.left.total, one_mul]
  exact congrArg Complex.re (h (outer (b j) (b j))).symm

/-- Entropy of a finite joint law is bounded by the sum of its marginal entropies. -/
theorem classicalEntropy_subadditive (r : ι → κ → ℝ) (hr : ∀ i j, 0 ≤ r i j)
    (hm : (∑ i, ∑ j, r i j) = 1) :
    ∑ i, ∑ j, entropyWeight (r i j) ≤
      (∑ i, entropyWeight (∑ j, r i j)) + (∑ j, entropyWeight (∑ i, r i j)) := by
  let p (i : ι) := ∑ j, r i j
  let q (j : κ) := ∑ i, r i j
  have hp (i : ι) : 0 ≤ p i := Finset.sum_nonneg fun j _ => hr i j
  have hq (j : κ) : 0 ≤ q j := Finset.sum_nonneg fun i _ => hr i j
  have hpoint (i : ι) (j : κ) :
      entropyWeight (r i j) ≤
        r i j * (-Real.log (p i)) + r i j * (-Real.log (q j)) + (p i * q j - r i j) := by
    rcases (hr i j).eq_or_lt with hz | hpos
    · simp only [← hz, entropyWeight, neg_zero, zero_mul, zero_add, sub_zero]
      exact mul_nonneg (hp i) (hq j)
    · have hpi : 0 < p i := hpos.trans_le (Finset.single_le_sum (fun j _ => hr i j)
        (Finset.mem_univ j))
      have hqj : 0 < q j := hpos.trans_le (Finset.single_le_sum (fun i _ => hr i j)
        (Finset.mem_univ i))
      have h := add_entropyWeight_le (hr i j) (mul_pos hpi hqj)
      rw [Real.log_mul hpi.ne' hqj.ne', mul_add] at h
      simp only [mul_neg]
      linarith
  have hleft : (∑ i, ∑ j, r i j * (-Real.log (p i))) = ∑ i, entropyWeight (p i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, entropyWeight]
    change p i * (-Real.log (p i)) = -p i * Real.log (p i)
    ring
  have hright : (∑ i, ∑ j, r i j * (-Real.log (q j))) = ∑ j, entropyWeight (q j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, entropyWeight]
    change q j * (-Real.log (q j)) = -q j * Real.log (q j)
    ring
  have hqmass : (∑ j, q j) = 1 := by
    change (∑ j, ∑ i, r i j) = _
    rw [Finset.sum_comm, hm]
  have hproduct : (∑ i, ∑ j, p i * q j) = 1 := by
    simp only [← Finset.mul_sum, hqmass, mul_one]
    exact hm
  change _ ≤ (∑ i, entropyWeight (p i)) + (∑ j, entropyWeight (q j))
  calc
    _ ≤ ∑ i, ∑ j,
        (r i j * (-Real.log (p i)) + r i j * (-Real.log (q j)) + (p i * q j - r i j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hleft, hright, hproduct, hm, sub_self, add_zero]

theorem entropy_subadditive [FiniteDimensional ℂ H.E] [FiniteDimensional ℂ K.E]
    (J : Split H K L) {ρ : State L} {σ : State H} {τ : State K}
    (hσ : Reduced J.left.pull ρ σ) (hτ : Reduced J.right.pull ρ τ)
    {s t u : ℝ} (hs : EntropyRead σ s) (ht : EntropyRead τ t) (hu : EntropyRead ρ u) :
    u ≤ s + t := by
  obtain ⟨a, p, hp, hpm, hpr⟩ := finiteSpectral σ
  obtain ⟨b, q, hq, hqm, hqr⟩ := finiteSpectral τ
  have hsa : s = ∑ i, entropyWeight (basisProb σ a i) := by
    simpa only [basisProb_of_read σ a p hpr] using
      entropyRead_unique hs (entropy_spectral σ a p hp hpm hpr)
  have htb : t = ∑ j, entropyWeight (basisProb τ b j) := by
    simpa only [basisProb_of_read τ b q hqr] using
      entropyRead_unique ht (entropy_spectral τ b q hq hqm hqr)
  let r (i : Fin (Module.finrank ℂ H.E)) (j : Fin (Module.finrank ℂ K.E)) :=
    basisProb ρ (productBasis J a b) (i, j)
  have hm : (∑ i, ∑ j, r i j) = 1 := by
    simpa only [Fintype.sum_prod_type, r] using basisProb_sum ρ (productBasis J a b)
  calc
    _ ≤ ∑ k, entropyWeight (basisProb ρ (productBasis J a b) k) :=
      entropy_le_measurement hu (productBasis J a b)
    _ = ∑ i, ∑ j, entropyWeight (r i j) := by rw [Fintype.sum_prod_type]
    _ ≤ (∑ i, entropyWeight (∑ j, r i j)) + (∑ j, entropyWeight (∑ i, r i j)) :=
      classicalEntropy_subadditive r (fun i j => basisProb_nonneg ρ _ (i, j)) hm
    _ = _ := by
      rw [hsa, htb]
      simp only [r, productBasis_prob_left J a b hσ, productBasis_prob_right J a b hτ]

end QG.Scalar.Records
