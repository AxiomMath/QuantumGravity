import QG.Scalar.Scattering.Trees.Vertices.WardHigherTree

/-! The degree-five tree only needs the stationary degree-two corrections. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel WardJet WardFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev treeDensityAtTop (c : Constants) (k : ι → Four) (U : Finset ι → Mode) :=
  jetLagrangianAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
    (derivativeMultiplier k) U Finset.univ

omit [Fintype ι] in
private theorem symm_canonical_metric (v : ℂ) (U : Finset ι → Mode)
    (hU : ∀ B i j, (U B).1 i j = (U B).1 j i) :
    (matrixOfCoefficients (jetMetric v U))ᵀ = matrixOfCoefficients (jetMetric v U) := by
  apply Matrix.ext
  intro i j
  ext B
  change jetMetric v U B j i = jetMetric v U B i j
  have he : (jetMetric v U B)ᵀ = jetMetric v U B := by
    simp only [jetMetric, Matrix.transpose_add, Matrix.transpose_smul,
      show (U B).1ᵀ = (U B).1 from Matrix.ext fun a b => hU B b a]
    split <;> simp
  exact congrArg (fun G : CTensor => G i j) he

private theorem product_top_zero (N : ℕ) (A : Finset ι) (q E : WardJet ι)
    (hcard : Fintype.card ι = N + A.card) (hq : ∀ B, B ≠ A → q B = 0)
    (hE : ∀ B, B.card ≤ N → E B = 0) : (q * E) Finset.univ = 0 := by
  rw [WardJet.mul_apply]
  unfold QG.Scalar.Scattering.jetMul
  apply Finset.sum_eq_zero
  intro B _
  by_cases hB : B = A
  · rw [hB, hE, mul_zero]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard]
    omega
  · rw [hq _ hB, zero_mul]

set_option maxHeartbeats 1000000 in
/-- Changing one nonempty jet slot leaves the conserving top action fixed
when the complementary Euler slots already vanish. -/
theorem jetLagrangian_top_update_of_stationary (c : Constants) (k : ι → Four)
    (hzero : ∑ a, k a = 0) (U : Finset ι → Mode) (A : Finset ι) (hA : A.Nonempty)
    (z : Mode) (N : ℕ) (hcard : Fintype.card ι = N + A.card) (hU₀ : U ∅ = 0)
    (hU : ∀ B i j, (U B).1 i j = (U B).1 j i)
    (hz : ∀ i j, z.1 i j = z.1 j i)
    (hE : ∀ B, B.card ≤ N → wardEuler c k U B = 0) :
    treeDensityAtTop c k (Function.update U A z) = treeDensityAtTop c k U := by
  let U' := Function.update U A z
  let D := momentumFrame k
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v^2
  let t : ℂ := (2 : ℂ)⁻¹
  let G := jetMetric v U
  let G' := jetMetric v U'
  let g := matrixOfCoefficients G
  let g' := matrixOfCoefficients G'
  let h := matrixOfCoefficients (inverseMetricJet G)
  let h' := matrixOfCoefficients (inverseMetricJet G')
  let φ : WardJet ι := fun B => (U B).2
  let φ' : WardJet ι := fun B => (U' B).2
  let V : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G)
  let V' : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G')
  let E := D.metricEuler (constant α) (constant t) V g h φ
  let S := V * D.box h (D.connection (constant t) g h) φ
  obtain ⟨l, hl⟩ := hA.exists_mem
  let P := omitLabel l
  have hoff (B : Finset ι) (hB : B ≠ A) : U' B = U B := Function.update_of_ne hB z U
  have hU'₀ : U' ∅ = 0 := (hoff _ (Ne.symm hA.ne_empty)).trans hU₀
  have hU's (B : Finset ι) (i j : Index) : (U' B).1 i j = (U' B).1 j i := by
    by_cases he : B = A
    · subst B
      simpa only [U', Function.update_self] using hz i j
    · rw [hoff B he]
      exact hU B i j
  obtain ⟨hg, gh, hV⟩ := canonical_data_inverse_volume v U hU₀
  obtain ⟨hg', gh', hV'⟩ := canonical_data_inverse_volume v U' hU'₀
  have hpg : P.mapMatrix g' = P.mapMatrix g := by
    apply Matrix.ext
    intro i j
    ext B
    change P (g' i j) B = P (g i j) B
    by_cases hb : l ∈ B
    · simp [P, omitLabel_apply, hb]
    · have he : B ≠ A := fun he => hb (he.symm ▸ hl)
      rw [show P (g' i j) B = g' i j B by simp only [P, omitLabel_apply, ite_eq_right hb],
        show P (g i j) B = g i j B by simp only [P, omitLabel_apply, ite_eq_right hb]]
      change jetMetric v U' B i j = jetMetric v U B i j
      rw [jetMetric, jetMetric, hoff B he]
  have hph : P.mapMatrix h' = P.mapMatrix h := by
    have hre : P.mapMatrix g * P.mapMatrix h = 1 := by rw [← map_mul, gh, map_one]
    have hle : P.mapMatrix h' * P.mapMatrix g = 1 := by rw [← hpg, ← map_mul, hg', map_one]
    calc
      _ = P.mapMatrix h' * (P.mapMatrix g * P.mapMatrix h) := by rw [hre, mul_one]
      _ = _ := by rw [← mul_assoc, hle, one_mul]
  have hpφ : P φ' = P φ := by
    ext B
    by_cases hb : l ∈ B
    · simp [P, omitLabel_apply, hb]
    · have he : B ≠ A := fun he => hb (he.symm ▸ hl)
      change omitLabel l φ' B = omitLabel l φ B
      rw [omitLabel_apply, omitLabel_apply, ite_eq_right hb, ite_eq_right hb]
      exact congrArg Prod.snd (hoff B he)
  have hpV : P V' = P V := by
    apply sqrt_unique_of_origin
    · change omitLabel l V' ∅ = 1
      rw [omitLabel_apply, ite_eq_right (Finset.notMem_empty l)]
      exact volumeFactorJetWithHalf_empty _ _
    · change omitLabel l V ∅ = 1
      rw [omitLabel_apply, ite_eq_right (Finset.notMem_empty l)]
      exact volumeFactorJetWithHalf_empty _ _
    rw [← map_mul, ← map_mul, hV, hV', map_neg, map_neg, P.map_det, P.map_det, hpg]
  have hE' (B : Finset ι) (hB : B.card ≤ N) : (∀ i j, E i j B = 0) ∧ S B = 0 := by
    have he := (eval_canonical_euler k v α U B).trans (hE B hB)
    constructor
    · intro i j
      have hx := congrArg (fun M : Mode => M.1 i j) he
      change (constant (ι := ι) v * E i j) B = 0 at hx
      rw [constant_mul_apply] at hx
      exact (mul_eq_zero.mp hx).resolve_left (by change (c.vertex : ℂ) ≠ 0; exact_mod_cast (vertex_pos c).ne')
    · exact congrArg Prod.snd he
  have hδg (i j : Index) (B : Finset ι) (hB : B ≠ A) : ((g' - g) i j) B = 0 := by
    rw [Matrix.sub_apply, WardJet.sub_apply]
    change jetMetric v U' B i j - jetMetric v U B i j = 0
    rw [jetMetric, jetMetric, hoff B hB, sub_self]
  have hδφ (B : Finset ι) (hB : B ≠ A) : (φ' - φ) B = 0 := by
    rw [WardJet.sub_apply]
    change (U' B).2 - (U B).2 = 0
    rw [hoff B hB, sub_self]
  have hgeom := density_variation k l α t (half_add_half ι)
    (symm_canonical_metric v U hU) (symm_canonical_metric v U' hU's)
    (inverse_is_symmetric (symm_canonical_metric v U hU) gh)
    hg gh hg' gh' (volume_isUnit_of_inverse gh hV) hV hV' hpg hph hpφ hpV
  have htop (i : Index) : derivativeMultiplier k Finset.univ i = 0 := by
    simp [derivativeMultiplier, hzero, minkowski]
  have hm (i j : Index) : (E i j * (g' - g) i j) Finset.univ = 0 := by
    rw [mul_comm]
    exact product_top_zero N A _ _ hcard (hδg i j) (fun B hB => (hE' B hB).1 i j)
  have hscalar : ((φ' - φ) * S) Finset.univ = 0 :=
    product_top_zero N A _ _ hcard hδφ (fun B hB => (hE' B hB).2)
  have he := congrArg (fun f : WardJet ι => f Finset.univ) hgeom
  change (D.density (constant α) (constant t) g' h' φ' V' -
    D.density (constant α) (constant t) g h φ V) Finset.univ =
    (contract E (g' - g) + (φ' - φ) * S + _) Finset.univ at he
  simp only [WardJet.sub_apply, WardJet.add_apply, WardJet.sum_apply, D, momentumFrame_diff, QG.Scalar.Scattering.jetD, htop,
    zero_mul, Finset.sum_const_zero, add_zero, contract_entries, hm, hscalar] at he
  have hd (F : Finset ι → Mode) := eval_canonical_density k v α F Finset.univ
  exact (hd U').symm.trans ((sub_eq_zero.mp he).trans (hd U))

omit [Fintype ι] in
private theorem wardEuler_eq_of_low_agreement (c : Constants) (k : ι → Four)
    (U U' : Finset ι → Mode) (h₀ : U ∅ = 0) (N : ℕ)
    (he : ∀ B, B.card ≤ N → U' B = U B) (B : Finset ι) (hB : B.card ≤ N) :
    wardEuler c k U' B = wardEuler c k U B := by
  obtain rfl | hn := B.eq_empty_or_nonempty
  · rw [wardEuler_empty, wardEuler_empty]
  have hd : TopDelta B U' U 0 :=
    ⟨fun C hC => he C ((Finset.card_lt_card hC).le.trans hB),
      by rw [he B hB, add_zero]⟩
  have h := (jetEulerAt_topDelta_symbol c k B hn U' U h₀ 0 hd (by simp)).2
  have hRicci : linearRicciSymbol (derivativeMultiplier k B) (0 : CTensor) = 0 := by
    ext i j
    simp [linearRicciSymbol, flatTrace, flatDivergence]
  have hSymbol : linearEulerSymbol (derivativeMultiplier k B) (0 : Mode) = 0 := by
    simp [linearEulerSymbol, hRicci, flatTraceReverse, flatRaise, flatTrace]
  simpa only [hSymbol, add_zero] using h

/-- The literal canonical five-leg amplitude equals the top coefficient
formed with the stationary singleton and pair fields. -/
theorem five_tree_eq_pair_density (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : Fintype.card ι = 5) (hzero : ∑ a, k a = 0)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0) :
    tree c k u = treeDensityAtTop c k (wardPartial c k u 1) := by
  classical
  let U := wardPartial c k u 1
  let U' := wardPartial c k u 2
  let f (T : Finset (Finset ι)) (B : Finset ι) := if B ∈ T then U' B else U B
  let T := (Finset.univ : Finset ι).powersetCard 3
  have hT (B : Finset ι) : B ∈ T ↔ B.card = 3 := by simp [T]
  have h₀ : U ∅ = 0 := wardPartial_momentum_zero c k u 1
  have hE (B : Finset ι) (hB : B.card ≤ 2) : wardEuler c k U B = 0 :=
    wardPartial_stationary c k u hs hfree 1 (by omega)
      (fun C hC hC' => hpair C (by omega)) B hB
  have hf (S : Finset (Finset ι)) (hS : S ⊆ T) :
      treeDensityAtTop c k (f S) = treeDensityAtTop c k U := by
    induction S using Finset.induction_on with
    | empty => simp [f]
    | @insert B S hB ih =>
      have hS' : S ⊆ T := (Finset.subset_insert B S).trans hS
      have hc : B.card = 3 := (hT B).mp (hS (Finset.mem_insert_self B S))
      have hfc (C : Finset ι) (hC : C.card ≤ 2) : f S C = U C := by
        have he : C ∉ S := fun he => by have := (hT C).mp (hS' he); omega
        exact ite_eq_right he
      have hU₀ : f S ∅ = 0 := (hfc ∅ (by simp)).trans h₀
      have hs' (C : Finset ι) (i j : Index) : (f S C).1 i j = (f S C).1 j i := by
        unfold f
        split
        · exact wardPartial_symm c k u hs 2 C i j
        · exact wardPartial_symm c k u hs 1 C i j
      have hu : f (insert B S) = Function.update (f S) B (U' B) := by
        funext C
        by_cases he : C = B
        · subst C
          simp [f]
        · simp [f, he]
      rw [hu, jetLagrangian_top_update_of_stationary c k hzero (f S) B
        (Finset.card_pos.mp (by omega)) (U' B) 2 (by omega) hU₀ hs'
        (wardPartial_symm c k u hs 2 B)
        (fun C hC => (wardEuler_eq_of_low_agreement c k U (f S) h₀ 2 hfc C hC).trans (hE C hC))]
      exact ih hS'
  have he : f T = U' := by
    funext B
    by_cases hB : B.card = 3
    · exact ite_eq_left ((hT B).mpr hB)
    · simp only [f, ite_eq_right (fun he => hB ((hT B).mp he))]
      simp only [U', U, jetPartialTree, ite_eq_right hB, add_zero]
  rw [tree_eq_jetTree, jetTree, hcard]
  change treeDensityAtTop c k U' = _
  rw [← he]
  exact hf T (fun _ hb => hb)

end QG.Scalar.Scattering
