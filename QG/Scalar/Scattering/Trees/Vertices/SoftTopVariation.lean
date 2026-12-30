import QG.Scalar.Scattering.Trees.Vertices.WardHigherDensity
import QG.Scalar.Scattering.Trees.Vertices.FiveStationaryReduction

/-! The top density is the exact variation in the slots containing one label. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering

open ScalarModel WardJet WardFrame
open private symm_canonical_metric from QG.Scalar.Scattering.Trees.Vertices.FiveStationaryReduction

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem softTopVariation_omit_product (b : ι) (q E : WardJet ι) :
    ((omitLabel b q - q) * E) Finset.univ =
      -(∑ B ∈ Finset.univ.powerset.filter (fun B => b ∈ B), E (Finset.univ \ B) * q B) := by
  rw [WardJet.mul_apply]
  unfold QG.Scalar.Scattering.jetMul
  rw [← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hB : b ∈ B
  · simp [WardJet.sub_apply, omitLabel_apply, hB, mul_comm]
  · simp [WardJet.sub_apply, omitLabel_apply, hB]

/-- At a conserving total, deleting every coefficient that contains one label
expresses the top density as the contraction with the complementary Euler slots. -/
theorem softTopVariation (c : Constants) (k : ι → Four) (b : ι)
    (hzero : ∑ a, k a = 0) (U : Finset ι → Mode)
    (hU₀ : U ∅ = 0) (hU : ∀ B i j, (U B).1 i j = (U B).1 j i) :
    treeDensityAtTop c k U =
      ∑ B ∈ Finset.univ.powerset.filter (fun B => b ∈ B),
        ((∑ i, ∑ j, (wardEuler c k U (Finset.univ \ B)).1 i j * (U B).1 i j) +
          (wardEuler c k U (Finset.univ \ B)).2 * (U B).2) := by
  let D := momentumFrame k
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v ^ 2
  let t : ℂ := (2 : ℂ)⁻¹
  let G := jetMetric v U
  let g := matrixOfCoefficients G
  let h := matrixOfCoefficients (inverseMetricJet G)
  let φ : WardJet ι := fun B => (U B).2
  let V : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G)
  let P := omitLabel b
  let g' := g.map P
  let h' := h.map P
  let φ' := P φ
  let V' := P V
  let E := D.metricEuler (constant α) (constant t) V g h φ
  let S := V * D.box h (D.connection (constant t) g h) φ
  let slots := Finset.univ.powerset.filter (fun B : Finset ι => b ∈ B)
  let M (B : Finset ι) (i j : Index) := (wardEuler c k U (Finset.univ \ B)).1 i j * (U B).1 i j
  let N (B : Finset ι) := (wardEuler c k U (Finset.univ \ B)).2 * (U B).2
  obtain ⟨hg, gh, hv⟩ := canonical_data_inverse_volume v U hU₀
  have hs : gᵀ = g := symm_canonical_metric v U hU
  have hs' : g'ᵀ = g' := by
    change gᵀ.map P = g.map P
    rw [hs]
  have hg' : h' * g' = 1 := by
    change P.mapMatrix h * P.mapMatrix g = 1
    rw [← map_mul, hg, map_one]
  have gh' : g' * h' = 1 := by
    change P.mapMatrix g * P.mapMatrix h = 1
    rw [← map_mul, gh, map_one]
  have hv' : V' * V' = -g'.det := by
    change P V * P V = -(P.mapMatrix g).det
    rw [← map_mul, hv, map_neg, P.map_det]
  have hpg : g'.map P = g.map P :=
    Matrix.ext fun i j => omitLabel_idempotent b (g i j)
  have hph : h'.map P = h.map P :=
    Matrix.ext fun i j => omitLabel_idempotent b (h i j)
  have hvar := density_variation k b α t (half_add_half ι) hs hs'
    (inverse_is_symmetric hs gh) hg gh hg' gh' (volume_isUnit_of_inverse gh hv) hv hv'
    hpg hph (omitLabel_idempotent b φ) (omitLabel_idempotent b V)
  have htop (i : Index) : derivativeMultiplier k Finset.univ i = 0 := by
    simp [derivativeMultiplier, hzero, minkowski]
  have hz : D.density (constant α) (constant t) g' h' φ' V' Finset.univ = 0 := by
    have he := congrArg (fun f : WardJet ι => f Finset.univ)
      (omitCoordinate_density b k α t (half_add_half ι) hs hg gh φ V)
    simpa only [omitLabel_apply, Finset.mem_univ, ite_true] using he
  have he := congrArg (fun f : WardJet ι => f Finset.univ) hvar
  change (D.density (constant α) (constant t) g' h' φ' V' -
    D.density (constant α) (constant t) g h φ V) Finset.univ = _ at he
  simp only [WardJet.sub_apply, WardJet.add_apply, WardJet.sum_apply, hz, zero_sub,
    momentumFrame_diff, QG.Scalar.Scattering.jetD, htop, zero_mul,
    Finset.sum_const_zero, add_zero] at he
  have hm (i j : Index) :
      (E i j * (g' - g) i j) Finset.univ = -(∑ B ∈ slots, M B i j) := by
    change (E i j * (P (g i j) - g i j)) Finset.univ = _
    rw [mul_comm, softTopVariation_omit_product]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun B hB => ?_
    have hb := (Finset.mem_filter.mp hB).2
    have hG : g i j B = v * (U B).1 i j := by
      change jetMetric v U B i j = _
      simp only [jetMetric, ite_eq_right (Finset.ne_empty_of_mem hb),
        zero_add, Matrix.smul_apply, smul_eq_mul]
    have hE := congrArg (fun m : Mode => m.1 i j)
      (eval_canonical_euler k v α U (Finset.univ \ B))
    change (constant (ι := ι) v * E i j) (Finset.univ \ B) =
      (wardEuler c k U (Finset.univ \ B)).1 i j at hE
    rw [constant_mul_apply] at hE
    change E i j (Finset.univ \ B) * g i j B =
      (wardEuler c k U (Finset.univ \ B)).1 i j * (U B).1 i j
    rw [hG, ← hE]
    ring
  have hn : ((φ' - φ) * S) Finset.univ = -(∑ B ∈ slots, N B) := by
    change ((P φ - φ) * S) Finset.univ = _
    rw [softTopVariation_omit_product]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun B _ => ?_
    exact congrArg (fun y : ℂ => y * (U B).2)
      (congrArg Prod.snd (eval_canonical_euler k v α U (Finset.univ \ B)))
  have hSwap : (∑ i, ∑ j, ∑ B ∈ slots, M B i j) = ∑ B ∈ slots, ∑ i, ∑ j, M B i j := by
    calc
      _ = ∑ i, ∑ B ∈ slots, ∑ j, M B i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  apply neg_injective
  calc
    -treeDensityAtTop c k U = -(D.density (constant α) (constant t) g h φ V Finset.univ) :=
      congrArg Neg.neg (eval_canonical_density k v α U Finset.univ).symm
    _ = (contract E (g' - g)) Finset.univ + ((φ' - φ) * S) Finset.univ := he
    _ = _ := by
      change _ = -(∑ B ∈ slots, ((∑ i, ∑ j, M B i j) + N B))
      simp only [contract_entries, WardJet.sum_apply, hm, hn, Finset.sum_neg_distrib,
        hSwap, Finset.sum_add_distrib, neg_add]

end QG.Scalar.Scattering
