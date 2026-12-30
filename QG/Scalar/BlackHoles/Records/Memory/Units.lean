import QG.ScalarModel.BlackHoles.RecordTape

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.RecordTape

variable {ι : Type} [Fintype ι]

theorem ket_inner (i j : ι) : ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 :=
  (EuclideanSpace.basisFun ι ℂ).inner_eq_ite i j

theorem mu_ket (i j k : ι) :
    mu i j (ket k) = if j = k then ket i else 0 := by
  rw [mu, outer, InnerProductSpace.rankOne_apply, ket_inner]
  by_cases h : j = k <;> simp [h]

theorem ketEntry (i j u v : ι) :
    ⟪ket u, mu i j (ket v)⟫_ℂ = if u = i ∧ v = j then 1 else 0 := by
  rw [mu_ket]
  by_cases h : j = v
  · subst v
    simpa using ket_inner u i
  · simp [h, Ne.symm h]

theorem op_ext_ket {S T : Op (Register ι)}
    (h : ∀ i j : ι, ⟪ket i, S (ket j)⟫_ℂ = ⟪ket i, T (ket j)⟫_ℂ) : S = T := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
  intro j
  apply PiLp.ext
  intro i
  change (S (ket j)).ofLp i = (T (ket j)).ofLp i
  simpa only [ket, EuclideanSpace.basisFun_inner] using h i j

theorem expand_mu (S : Op (Register ι)) :
    S = ∑ i, ∑ j, ⟪ket i, S (ket j)⟫_ℂ • mu i j := by
  apply op_ext_ket
  intro u v
  symm
  calc
    _ = ∑ i : ι, ∑ j : ι,
        if u = i then if v = j then ⟪ket i, S (ket j)⟫_ℂ else 0 else 0 := by
      simp only [sum_apply, inner_sum, smul_apply, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ketEntry, ite_and]
      simp only [mul_ite, mul_one, mul_zero]
    _ = _ := by
      simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const_zero]

theorem blockEntry (P : Tape) (A : P.Part) (x y u v : P.String) :
    ⟪ket u, blockUnit P A x y (ket v)⟫_ℂ =
      if identical P A u x ∧ identical P A v y ∧ identical P Aᶜ u v then 1 else 0 := by
  calc
    _ = ∑ i : P.String, ∑ j : P.String,
        if u = i then if v = j then
          if identical P A i x ∧ identical P A j y ∧ identical P Aᶜ i j
          then (1 : ℂ) else 0 else 0 else 0 := by
      simp only [blockUnit, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : identical P A i x ∧ identical P A j y ∧ identical P Aᶜ i j
      · simp only [ite_eq_left h]
        rw [ketEntry]
        by_cases hi : u = i <;> by_cases hj : v = j <;> simp [hi, hj]
      · simp [h]
    _ = _ := by
      simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const_zero]

end QG.Scalar.Records
