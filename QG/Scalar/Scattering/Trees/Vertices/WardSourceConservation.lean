import QG.Scalar.Scattering.Trees.Vertices.WardSourceSymmetry
import QG.Scalar.Scattering.Trees.Vertices.WardProbeFlow
import QG.Scalar.Scattering.Trees.Vertices.WardMomentumLocality

/-! Exact source conservation at an arbitrary subset with stationary proper subsets. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel WardFrame WardJet

variable {ι : Type} [DecidableEq ι]

set_option maxHeartbeats 1200000 in
theorem jetEulerAt_conserved_of_proper_stationary (c : Constants) (k : ι → Four)
    (u : Finset ι → Mode) (hu : u ∅ = 0) (hs : ∀ B i j, (u B).1 i j = (u B).1 j i)
    (A : Finset ι) (l : ι) (hl : l ∉ A) :
    let E := jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1 (derivativeMultiplier k)
    (∀ B ⊂ A, E u B = 0) →
    ∀ j, ∑ i, derivativeMultiplier k A i * (E u A).1 i j = 0 := by
  intro E hE j
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v^2
  let half : ℂ := (2 : ℂ)⁻¹
  let k' := Function.update k l (-(∑ a ∈ A, k a))
  let d' := derivativeMultiplier k'
  let p := fun a => d' {a}
  let D := momentumFrame k'
  let E' := jetEulerAt v α half 1 d'
  let G := jetMetric v u
  let g := matrixOfCoefficients G
  let h := matrixOfCoefficients (inverseMetricJet G)
  let V : WardJet ι := volumeFactorJetWithHalf half (metricDeterminantJet G)
  let φ : WardJet ι := fun B => (u B).2
  let M := D.metricEuler (constant α) (constant half) V g h φ
  let S := insert l A
  let mark (a : Index) : ℂ := if a = j then 1 else 0
  let ξ (a : Index) : WardJet ι := fun B => if B = {l} then wardSign a * mark a else 0
  have hξ (a : Index) : SupportedAt l (ξ a) := by
    intro B hB
    have he : B ≠ {l} := fun he => hB (by simp [he])
    exact ite_eq_right he
  let C : D.CoordinateChange := flowCoordinate p ξ hξ
  let P := omitLabel l
  let g' := C.pullTensor g
  let h' := C.pullInverse h
  let V' := C.jacobian.det * C.pull V
  let φ' := C.pull φ
  let L := D.density (constant α) (constant half) g h φ V
  let L' := D.density (constant α) (constant half) g' h' φ' V'
  have hv : v ≠ 0 := by
    change (c.vertex : ℂ) ≠ 0
    exact_mod_cast (vertex_pos c).ne'
  have hhalf : (constant half : WardJet ι) + constant half = 1 := half_add_half ι
  have hG₀ : G ∅ = metricEta := by simp [G, jetMetric, hu]
  have hsg : gᵀ = g := by
    apply Matrix.ext
    intro a b
    ext B
    change G B b a = G B a b
    have hG : (G B)ᵀ = G B := by
      simp only [G, jetMetric, Matrix.transpose_add, Matrix.transpose_smul,
        show (u B).1ᵀ = (u B).1 from Matrix.ext fun i j => hs B j i]
      split <;> simp
    exact congrArg (fun Z : CTensor => Z a b) hG
  obtain ⟨hg, gh, hV⟩ := canonical_data_inverse_volume v u hu
  have hVunit := volume_isUnit_of_inverse gh hV
  have hsh := inverse_is_symmetric hsg gh
  obtain ⟨hpg, hph, hpV⟩ := omitLabel_flow_data p ξ hξ g h V
  have hpφ : P φ' = P φ := omitLabel_flowPull p ξ hξ φ
  have hδg := (tensorSupportedAt_iff l _ _).mp hpg
  have hδφ := (omitLabel_eq_iff l _ _).mp hpφ
  have hE' (B : Finset ι) (hB : B ⊆ A) : E' u B = E u B :=
    jetEulerAt_local_multiplier A v α half 1
      (fun R hR => derivativeMultiplier_update_off k l _ (fun h => hl (hR h))) u hB
  have hread (B : Finset ι) :
      (matrixAtSlot B (constant v • M), (V * D.box h (D.connection (constant half) g h) φ) B) =
        E' u B := eval_canonical_euler k' v α u B
  have hreadM (B : Finset ι) (a b : Index) : v * M a b B = (E' u B).1 a b := by
    have he := congrArg (fun e : Mode => e.1 a b) (hread B)
    change (constant (ι := ι) v * M a b) B = _ at he
    rwa [constant_mul_apply] at he
  have hme (B : Finset ι) (hB : B ⊂ A) (a b : Index) : M a b B = 0 := by
    have he := hreadM B a b
    rw [hE' B hB.subset, hE B hB, Prod.fst_zero, Matrix.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left hv
  have hbox (B : Finset ι) (hB : B ⊂ A) :
      (V * D.box h (D.connection (constant half) g h) φ) B = 0 := by
    have he := congrArg Prod.snd (hread B)
    rwa [hE' B hB.subset, hE B hB] at he
  have hsum : (∑ a ∈ S, k' a) = 0 := by
    rw [show S = insert l A from rfl, Finset.sum_insert hl]
    have he : (∑ a ∈ A, k' a) = ∑ a ∈ A, k a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ l := fun h => hl (h ▸ ha)
      simp [k', hne]
    rw [he]
    simp [k']
  have hz (a : Index) : d' S a = 0 := by simp [d', derivativeMultiplier, hsum, minkowski]
  have hp (a : Index) : p l a = -derivativeMultiplier k A a := by
    have he := (canonical_derivativeMultiplier k' S a).trans (hz a)
    have hAl := derivativeMultiplier_update_off k l (-(∑ a ∈ A, k a)) hl
    rw [show S = insert l A from rfl, Finset.sum_insert hl, canonical_derivativeMultiplier] at he
    change p l a + d' A a = 0 at he
    rw [show d' A = derivativeMultiplier k A from hAl] at he
    exact eq_neg_of_add_eq_zero_left he
  have hL : L' S = L S := by
    have he := C.pull_density (constant α) (constant half) (flowPull_constant p ξ hξ α)
      (flowPull_constant p ξ hξ half) hhalf hsg hg gh φ V
    have hf := flow_density_top p ξ hξ L S fun a =>
      (canonical_derivativeMultiplier k' S a).trans (hz a)
    exact (congrArg (fun q : WardJet ι => q S) he).trans hf
  have hvar := density_variation k' l α half hhalf hsg (C.pullTensor_symm hsg) hsh hg gh
    (C.pullInverse_left hg) (C.pullInverse_right gh) hVunit hV (flow_volume_square p ξ hξ g V hV)
    hpg hph hpφ hpV
  have hm (a b : Index) :
      ((g' - g) a b * M a b) S = (g' - g) a b {l} * M a b A :=
    probe_product A hl (hδg a b) fun B hB => hme B hB a b
  have hφl : (φ' - φ) {l} = 0 := by
    rw [WardJet.sub_apply]
    exact sub_eq_zero.mpr (flowPull_atSingleton p ξ hξ φ)
  have hφS : ((φ' - φ) * (V * D.box h (D.connection (constant half) g h) φ)) S = 0 := by
    rw [probe_product A hl hδφ hbox, hφl, zero_mul]
  have hjet := congrArg (fun q : WardJet ι => q S) hvar
  change (L' - L) S =
    (contract M (g' - g) + (φ' - φ) * (V * D.box h (D.connection (constant half) g h) φ) +
      ∑ a, D.diff a (constant α *
        palatiniCurrent (fun i => D.connection (constant half) g' h' i -
          D.connection (constant half) g h i) (V • h) a -
        D.scalarCurrent (V • h) φ (φ' - φ) a)) S at hjet
  rw [WardJet.sub_apply, hL, sub_self, contract_comm M] at hjet
  have hdiv (a : Index) (f : WardJet ι) : D.diff a f S = 0 := by
    rw [momentumFrame_diff]
    change d' S a * f S = 0
    rw [hz, zero_mul]
  simp only [WardJet.add_apply, WardJet.sum_apply, hφS, hdiv, Finset.sum_const_zero, add_zero, contract_entries, hm] at hjet
  have hslot (a b : Index) :
      (g' - g) a b {l} = p l a * mark b + mark a * p l b := by
    let N := flowDerivatives p ξ
    have hN (a b : Index) : matrixAtSlot {l} N a b = p l b * (wardSign a * mark a) := by
      change diff p b (ξ a) {l} = _
      rw [diff_apply]
      simp [ξ]
    have hsign (a : Index) : wardSign a * wardSign a = 1 := by
      by_cases ha : a = 0 <;> simp [wardSign, ha]
    have he := congrArg (fun T : CTensor => T a b) (flow_tensor_delta_singleton p ξ hξ g)
    change (g' - g) a b {l} =
      ((matrixAtSlot {l} N)ᵀ * matrixAtSlot ∅ g + matrixAtSlot ∅ g * matrixAtSlot {l} N) a b at he
    rw [he, matrixAtSlot_ofCoefficients, hG₀]
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, metricEta_apply_sign,
      hN, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    calc
      _ = p l a * (wardSign b * wardSign b) * mark b +
          (wardSign a * wardSign a) * mark a * p l b := by ring
      _ = _ := by rw [hsign, hsign, mul_one, one_mul]
  have hsym (a b : Index) : M a b A = M b a A := by
    have he := D.metricEuler_symm (constant α) (constant half) V hhalf hVunit hsg hsh gh hg hV φ
    exact congrArg (fun f : WardJet ι => f A)
      (congrArg (fun T : Tensor (WardJet ι) => T a b) he).symm
  have hterm (a b : Index) : (g' - g) a b {l} * M a b A =
      (if b = j then p l a * M a b A else 0) +
      (if a = j then p l b * M a b A else 0) := by
    rw [hslot]
    simp only [mark, mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one, add_mul]
  have hfirst (a : Index) : (∑ b, if b = j then p l a * M a b A else 0) =
      p l a * M a j A := by simp
  have hsecond : (∑ a, ∑ b, if a = j then p l b * M a b A else 0) =
      ∑ b, p l b * M b j A := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun b _ => by rw [hsym j b]
  simp only [hterm, Finset.sum_add_distrib] at hjet
  rw [hsecond] at hjet
  simp only [hfirst] at hjet
  have hzero : (∑ a, derivativeMultiplier k A a * M a j A) = 0 := by
    simp only [hp, neg_mul, Finset.sum_neg_distrib] at hjet
    linear_combination hjet / 2
  have hcanonical (a : Index) : (E u A).1 a j = v * M a j A := by
    rw [hreadM, hE' A (Finset.Subset.refl _)]
  simp only [hcanonical, mul_left_comm _ v, ← Finset.mul_sum, hzero, mul_zero]

end QG.Scalar.Scattering
