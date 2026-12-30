import QG.Boson.Gaussian.Polynomial

/-! Gaussian coordinate restrictions and square estimates for Wick prefixes. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace QG.Boson

def wickPrefix (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ) (n : ℕ) : (Fin n → ℝ) → ℝ :=
  wickPoly (fun i j => B i.val j.val) (fun i => u i.val) r

def initial {m n : ℕ} (h : m ≤ n) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => x (Fin.castLE h i)

theorem initial_preserving {m n : ℕ} (h : m ≤ n) :
    MeasurePreserving (initial h) (gaussLaw 0) (gaussLaw 0) := by
  let p (j : Fin n) := j.val < m
  let e : Fin m ≃ {j : Fin n // p j} :=
    { toFun := fun i => ⟨Fin.castLE h i, i.isLt⟩
      invFun := fun j => ⟨j.1.val, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : {j : Fin n // p j} => ℝ) e
  have hE : MeasurePreserving E (gaussLaw 0) (Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_piCongrLeft (fun _ : {j : Fin n // p j} => gaussianReal 0 1) e
  have hsplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n => gaussianReal 0 1) p
  have hproj : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : {j : Fin n // p j} => gaussianReal 0 1).prod
        (Measure.pi fun _ : {j : Fin n // ¬ p j} => gaussianReal 0 1))
      (Measure.pi fun _ => gaussianReal 0 1) := measurePreserving_fst
  convert (hE.symm E).comp (hproj.comp hsplit) using 1
  · funext x i
    change x (Fin.castLE h i) = (Equiv.piCongrLeft (fun _ => ℝ) e).symm (fun j => x j.val) i
    rw [Equiv.piCongrLeft_symm_apply]
    rfl
  · rfl

private theorem sum_extend {m n : ℕ} (h : m ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.val < m then f i else 0) =
      ∑ i : Fin m, f (Fin.castLE h i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp
  rfl

private theorem sum_extend₂ {m n : ℕ} (h : m ≤ n) (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val < m ∧ j.val < m then f i j else 0) =
      ∑ i : Fin m, ∑ j : Fin m, f (Fin.castLE h i) (Fin.castLE h j) := by
  calc
    _ = ∑ i : Fin n, if i.val < m then (∑ j : Fin n, if j.val < m then f i j else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < m <;> simp [hi]
    _ = _ := by simp_rw [sum_extend h]

private theorem sum_tail {m n : ℕ} (h : m ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.val < m then 0 else f i) =
      (∑ i : Fin n, f i) - ∑ i : Fin m, f (Fin.castLE h i) := by
  rw [← sum_extend h f, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < m <;> simp [hi]

private theorem sum_tail₂ {m n : ℕ} (h : m ≤ n) (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val < m ∧ j.val < m then 0 else f i j) =
      (∑ i : Fin n, ∑ j : Fin n, f i j) -
        ∑ i : Fin m, ∑ j : Fin m, f (Fin.castLE h i) (Fin.castLE h j) := by
  rw [← sum_extend₂ h f, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.val < m ∧ j.val < m <;> simp [hij]

private def tailMatrix {n : ℕ} (m : ℕ) (B : ℕ → ℕ → ℝ) (i j : Fin n) : ℝ :=
  if i.val < m ∧ j.val < m then 0 else B i.val j.val

private def tailVector {n : ℕ} (m : ℕ) (u : ℕ → ℝ) (i : Fin n) : ℝ :=
  if i.val < m then 0 else u i.val

private theorem wickPrefix_sub (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ)
    {m n : ℕ} (h : m ≤ n) (x : Fin n → ℝ) :
    wickPrefix B u r n x - wickPrefix B u r m (initial h x) =
      wickPoly (tailMatrix m B) (tailVector m u) 0 x := by
  have hQ : wickQuad (tailMatrix m B) x =
      wickQuad (fun i j => B i.val j.val) x -
        wickQuad (fun i j => B i.val j.val) (initial h x) := by
    simp only [wickQuad, tailMatrix, ite_mul, zero_mul, sum_tail₂ h, initial]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp
  have hL : wickLinear (tailVector m u) x =
      wickLinear (fun i => u i.val) x - wickLinear (fun i => u i.val) (initial h x) := by
    simp only [wickLinear, tailVector, ite_mul, zero_mul, sum_tail h, initial, Fin.val_castLE]
  simp only [wickPrefix, wickPoly, hQ, hL, add_zero]
  ring

private def matrixMass (B : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, B i.val j.val ^ 2

private def vectorMass (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, u i.val ^ 2

private theorem matrixMass_eq (B : ℕ → ℕ → ℝ) (n : ℕ) :
    matrixMass B n =
      ∑ ij ∈ (Finset.range n) ×ˢ (Finset.range n), B ij.1 ij.2 ^ 2 := by
  rw [matrixMass, Finset.sum_product]
  calc
    _ = ∑ i : Fin n, ∑ j ∈ Finset.range n, B i.val j ^ 2 :=
      Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => B i.val j ^ 2) n
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, B i j ^ 2) n

private theorem vectorMass_eq (u : ℕ → ℝ) (n : ℕ) :
    vectorMass u n = ∑ i ∈ Finset.range n, u i ^ 2 :=
  Fin.sum_univ_eq_sum_range (fun i => u i ^ 2) n

private theorem wickPrefix_sub_sq (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ)
    (hs : ∀ i j, B i j = B j i) {m n : ℕ} (h : m ≤ n) :
    (∫ x, (wickPrefix B u r n x - wickPrefix B u r m (initial h x)) ^ 2 ∂gaussLaw 0) =
      (2 * matrixMass B n + vectorMass u n) - (2 * matrixMass B m + vectorMass u m) := by
  have hsym (i j : Fin n) : tailMatrix m B i j = tailMatrix m B j i := by
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp [tailMatrix, hi, hj, hs i.val j.val]
  simp_rw [wickPrefix_sub B u r h]
  rw [wickPoly_sq _ _ _ hsym]
  simp only [tailMatrix, tailVector, apply_ite (fun z : ℝ => z ^ 2), zero_pow (by decide : 2 ≠ 0),
    sum_tail₂ h, sum_tail h, Fin.val_castLE, matrixMass, vectorMass]
  ring

theorem wickPrefix_bound (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ)
    (hs : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2))
    (hu : Summable (fun i => u i ^ 2)) (n : ℕ) :
    (∫ x, (wickPrefix B u r n x) ^ 2 ∂gaussLaw 0) ≤
      2 * (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) + (∑' i, u i ^ 2) + r ^ 2 := by
  rw [wickPrefix, wickPoly_sq _ _ _ (fun i j => hs i.val j.val)]
  change 2 * matrixMass B n + vectorMass u n + r ^ 2 ≤ _
  rw [matrixMass_eq, vectorMass_eq]
  gcongr
  · exact hB.sum_le_tsum _ fun _ _ => sq_nonneg _
  · exact hu.sum_le_tsum _ fun _ _ => sq_nonneg _

private theorem tendsto_square_ranges :
    Tendsto (fun n : ℕ => (Finset.range n) ×ˢ (Finset.range n)) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone
  · intro m n h
    exact Finset.product_subset_product (Finset.range_mono h) (Finset.range_mono h)
  · intro s
    obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range (s.image Prod.fst)
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (s.image Prod.snd)
    refine ⟨max m n, fun ij hij => Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.range_mono (le_max_left m n) (hm (Finset.mem_image_of_mem _ hij))
    · exact Finset.range_mono (le_max_right m n) (hn (Finset.mem_image_of_mem _ hij))

private theorem mass_limit (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2))
    (hu : Summable (fun i => u i ^ 2)) :
    Tendsto (fun n => 2 * matrixMass B n + vectorMass u n) atTop
      (𝓝 (2 * (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) + (∑' i, u i ^ 2))) := by
  have htB : Tendsto (matrixMass B) atTop (𝓝 (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2)) := by
    have h := hB.hasSum.comp tendsto_square_ranges
    change Tendsto (fun n => ∑ ij ∈ (Finset.range n) ×ˢ (Finset.range n), B ij.1 ij.2 ^ 2)
      atTop _ at h
    simp_rw [← matrixMass_eq B] at h
    exact h
  have htU : Tendsto (vectorMass u) atTop (𝓝 (∑' i, u i ^ 2)) := by
    have h := hu.hasSum.tendsto_sum_nat
    simp_rw [← vectorMass_eq u] at h
    exact h
  exact (htB.const_mul 2).add htU

theorem wickPrefix_moment (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ)
    (hs : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2))
    (hu : Summable (fun i => u i ^ 2)) :
    Tendsto (fun n => ∫ x, (wickPrefix B u r n x)^2 ∂gaussLaw 0) atTop
      (𝓝 (2 * (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) + (∑' i, u i ^ 2) + r^2)) := by
  refine ((mass_limit B u hB hu).add_const (r^2)).congr fun n => ?_
  rw [wickPrefix, wickPoly_sq _ _ _ (fun i j => hs i.val j.val)]
  rfl

theorem wickPrefix_cauchy (B : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (r : ℝ)
    (hs : ∀ i j, B i j = B j i)
    (hB : Summable (fun ij : ℕ × ℕ => B ij.1 ij.2 ^ 2))
    (hu : Summable (fun i => u i ^ 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n (h : m ≤ n),
      (∫ x, (wickPrefix B u r n x - wickPrefix B u r m (initial h x)) ^ 2 ∂gaussLaw 0) < ε := by
  let S := 2 * (∑' ij : ℕ × ℕ, B ij.1 ij.2 ^ 2) + (∑' i, u i ^ 2)
  let F (n : ℕ) := 2 * matrixMass B n + vectorMass u n
  have ht : Tendsto F atTop (𝓝 S) := mass_limit B u hB hu
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hmn
  have hm' := hN m hm
  have hn' := hN n (hm.trans hmn)
  rw [Real.dist_eq] at hm' hn'
  rw [wickPrefix_sub_sq B u r hs hmn]
  change F n - F m < ε
  linarith [(abs_lt.mp hm').1, (abs_lt.mp hn').2]

end QG.Boson
