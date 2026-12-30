import QG.Scalar.Measurements.Area.Synthesis.MeshJetTransfer

/-! The exact Boolean expansion of an affine-quadratic exponent, with its
diagonal contributions included in the singleton coefficients. -/

noncomputable section

open Finset Function

namespace QG.Scalar.Measurements.Area.Synthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {α : Type} [DecidableEq α]

def AffineQuadratic.vertexCoeff (F : AffineQuadratic V) (z : V)
    (d : α → V) (δ : ℝ) (s : Finset α) : ℂ :=
  if s.card = 1 then ∑ i ∈ s, (F.slope z (d i) + (δ : ℂ) * F.hessian (d i) (d i) / 2)
  else (∑ i ∈ s, ∑ j ∈ s.erase i, F.hessian (d i) (d j)) / 2

theorem AffineQuadratic.vertexCoeff_singleton (F : AffineQuadratic V) (z : V)
    (d : α → V) (δ : ℝ) (i : α) :
    F.vertexCoeff z d δ {i} = F.slope z (d i) + (δ : ℂ) * F.hessian (d i) (d i) / 2 := by
  simp [vertexCoeff]

theorem AffineQuadratic.vertexCoeff_pair (F : AffineQuadratic V) (z : V)
    (d : α → V) (δ : ℝ) {i j : α} (hij : i ≠ j) :
    F.vertexCoeff z d δ {i, j} = F.hessian (d i) (d j) := by
  have hcard : ({i, j} : Finset α).card = 2 := card_eq_two.mpr ⟨i, j, hij, rfl⟩
  simp [vertexCoeff, hcard, hij, Ne.symm hij, F.symmetric (d j) (d i)]

private theorem supports_eq_union (D : Finset α) :
    singletonPairSupports D = D.powersetCard 1 ∪ D.powersetCard 2 := by
  ext s
  simp only [singletonPairSupports, mem_filter, mem_powerset, mem_union, mem_powersetCard]
  constructor
  · rintro ⟨h, hl, hu⟩
    have hh : s.card = 1 ∨ s.card = 2 := by omega
    exact hh.elim (fun h₁ => Or.inl ⟨h, h₁⟩) (fun h₂ => Or.inr ⟨h, h₂⟩)
  · rintro (⟨h, hc⟩ | ⟨h, hc⟩) <;> exact ⟨h, by omega, by omega⟩

private theorem sum_vertex_pair_insert (F : AffineQuadratic V) (z : V) (d : α → V)
    (δ : ℝ) {a : α} {D : Finset α} (ha : a ∉ D) :
    (∑ s ∈ (insert a D).powersetCard 2, F.vertexCoeff z d δ s) =
      (∑ s ∈ D.powersetCard 2, F.vertexCoeff z d δ s) + ∑ i ∈ D, F.hessian (d a) (d i) := by
  rw [powersetCard_succ_insert ha 1, sum_union]
  · rw [powersetCard_one, map_eq_image, image_image, sum_image]
    · congr 1
      exact sum_congr rfl fun i hi => F.vertexCoeff_pair z d δ (fun h => ha (h ▸ hi))
    · intro i hi j _ hij
      have hm : i ∈ ({a, j} : Finset α) := by
        rw [← show ({a, i} : Finset α) = {a, j} from hij]
        simp
      exact (mem_insert.mp hm).resolve_left (fun h => ha (h ▸ hi)) |> mem_singleton.mp
  · apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨s', hs', rfl⟩ := mem_image.mp ht
    exact ha ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))

private theorem AffineQuadratic.value_vertex (F : AffineQuadratic V) (z : V)
    (d : α → V) (δ : ℝ) (D : Finset α) :
    F.value (z + ∑ i ∈ D, δ • d i) =
      F.value z + (δ : ℂ) * (∑ i ∈ D, F.vertexCoeff z d δ {i}) +
        (δ : ℂ)^2 * (∑ s ∈ D.powersetCard 2, F.vertexCoeff z d δ s) := by
  induction D using Finset.induction_on with
  | empty =>
    have h : powersetCard 2 (∅ : Finset α) = ∅ := by
      ext s
      simp only [mem_powersetCard, subset_empty, notMem_empty, iff_false]
      rintro ⟨rfl, h⟩
      simp at h
    simp [h]
  | @insert a D ha ih =>
    let u := ∑ i ∈ D, δ • d i
    calc
      _ = F.value (z + u + δ • d a) := by rw [sum_insert ha]; congr 1; dsimp [u]; abel
      _ = F.value (z + u) + F.slope (z + u) (δ • d a) +
          F.hessian (δ • d a) (δ • d a) / 2 := F.value_add _ _
      _ = _ := by
        rw [ih, F.slope_add z u (δ • d a), sum_insert ha, sum_vertex_pair_insert F z d δ ha,
          F.vertexCoeff_singleton z d δ a]
        simp only [u, map_sum, map_smul, _root_.sum_apply, Complex.real_smul]
        simp_rw [smul_apply, Complex.real_smul, F.symmetric _ (d a),
          ← mul_sum]
        ring

/-- The true Gaussian exponent at each deterministic vertex has exactly
the supports used by the normalized mixed finite difference. -/
theorem AffineQuadratic.differenceVertex_eq (F : AffineQuadratic V) (z : V)
    (d : α → V) (δ : ℝ) {J D : Finset α} (hD : D ⊆ J) :
    differenceVertex δ (singletonPairSupports J) id (F.value z) (F.vertexCoeff z d δ) D =
      Complex.exp (F.value (z + ∑ i ∈ D, δ • d i)) := by
  rw [differenceVertex, show ((singletonPairSupports J).filter (fun s => id s ⊆ D)) =
    singletonPairSupports D from singletonPairSupports_filter J D hD]
  congr 1
  rw [supports_eq_union, sum_union (disjoint_powersetCard_of_ne (by decide) _ _),
    F.value_vertex z d δ D]
  have hsum (n : ℕ) :
      (∑ s ∈ D.powersetCard n, (δ : ℂ)^s.card * F.vertexCoeff z d δ s) =
        (δ : ℂ)^n * ∑ s ∈ D.powersetCard n, F.vertexCoeff z d δ s := by
    rw [mul_sum]
    exact sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]
  simp only [id_eq]
  rw [hsum 1, hsum 2, pow_one, powersetCard_one, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  ring

end QG.Scalar.Measurements.Area.Synthesis
