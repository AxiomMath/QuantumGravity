import QG.Scalar.Scattering.Trees.Vertices.WardHigherDensity
import QG.Scalar.Scattering.Trees.Vertices.WardStationaryTree

/-! The exact external Ward identity for the canonical tree at arbitrary arity. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel WardJet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An external pure gauge wave cancels at zero total transfer when the other
singletons are free and all recursively corrected transfers are non-null. -/
theorem tree_pureGauge_of_free (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : 3 ≤ Fintype.card ι) (hzero : (∑ a, k a) = 0)
    (hmass : ∀ A : Finset ι, 2 ≤ A.card → A.card + 2 ≤ Fintype.card ι → squareMass k A ≠ 0)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) (jetSeed u) {a} = 0)
    (l : ι) (b : Index → ℂ)
    (hGauge : u l = (flatGauge (momentumCovector (k l)) b, 0)) :
    tree c k u = 0 := by
  let d := derivativeMultiplier k
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v^2
  let t : ℂ := (2 : ℂ)⁻¹
  let E := jetEulerAt v α t 1 d
  let n := Fintype.card ι - 3
  let U := wardPartial c k u n
  let G := jetMetric v U
  let H := inverseMetricJet G
  let g := matrixOfCoefficients G
  let h := matrixOfCoefficients H
  let φ : WardJet ι := fun A => (U A).2
  let V : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G)
  let D := momentumFrame k
  have hv : v ≠ 0 := by
    change (c.vertex : ℂ) ≠ 0
    exact_mod_cast (vertex_pos c).ne'
  have hn : n + 1 = Fintype.card ι - 2 := by dsimp [n]; omega
  have hNc : n + 1 < Fintype.card ι := by omega
  have hU₀ : U ∅ = 0 := wardPartial_momentum_zero c k u n
  have hU₁ (a : ι) : U {a} = u a := wardPartial_atSingleton c k u n a
  have hUs (A : Finset ι) : (U A).1ᵀ = (U A).1 :=
    Matrix.ext fun i j => wardPartial_symm c k u hs n A j i
  have hG₀ : G ∅ = metricEta := by simp [G, jetMetric, hU₀]
  have hG₁ (a : ι) : G {a} = v • (u a).1 := by simp [G, jetMetric, hU₁]
  have hsg : gᵀ = g := by
    apply Matrix.ext
    intro i j
    ext A
    change G A j i = G A i j
    have he : (G A)ᵀ = G A := by
      simp only [G, jetMetric, Matrix.transpose_add, Matrix.transpose_smul, hUs]
      split <;> simp
    exact congrArg (fun M : CTensor => M i j) he
  obtain ⟨hh, hg, hV⟩ := canonical_data_inverse_volume v U hU₀
  have hE (A : Finset ι) (hA : A.card ≤ Fintype.card ι - 2) : E U A = 0 :=
    wardPartial_stationary c k u hs hfree n hNc
      (fun B hB hB' => hmass B hB (by omega)) A (by omega)
  have hEr (A : Finset ι) (hA : A.card ≤ Fintype.card ι - 2) :
      (∀ i j, D.metricEuler (constant α) (constant t) V g h φ i j A = 0) ∧
        (V * D.box h (D.connection (constant t) g h) φ) A = 0 := by
    have he := (eval_canonical_euler k v α U A).trans (hE A hA)
    constructor
    · intro i j
      have he' := congrArg (fun M : Mode => M.1 i j) he
      change (constant (ι := ι) v * D.metricEuler (constant α) (constant t) V g h φ i j) A = 0 at he'
      rw [constant_mul_apply] at he'
      exact (mul_eq_zero.mp he').resolve_left hv
    · exact congrArg Prod.snd he
  let p := fun a => derivativeMultiplier k {a}
  let z (i : Index) := -Complex.I * b i
  let ξ (i : Index) : WardJet ι := fun B => if B = {l} then wardSign i * (v * z i) else 0
  have hξ (i : Index) : SupportedAt l (ξ i) := by
    intro B hB
    have he : B ≠ {l} := fun he => hB (by simp [he])
    exact ite_eq_right he
  have hφ : φ {l} = 0 := by simp [φ, hU₁, hGauge]
  have hslot : let N := flowDerivatives p ξ
      matrixAtSlot {l} g =
        (matrixAtSlot {l} N)ᵀ * matrixAtSlot ∅ g + matrixAtSlot ∅ g * matrixAtSlot {l} N := by
    intro N
    have hn (i j : Index) : matrixAtSlot {l} N i j = p l j * (wardSign i * (v * z i)) := by
      change diff p j (ξ i) {l} = _
      rw [diff_apply]
      simp [ξ]
    have hsign (i : Index) : wardSign i * wardSign i = 1 := by by_cases hi : i = 0 <;> simp [wardSign, hi]
    rw [matrixAtSlot_ofCoefficients, matrixAtSlot_ofCoefficients, hG₀, hG₁, hGauge,
      flatGauge_multiplier_singleton k l b]
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, flatGauge,
      Matrix.of_apply, Matrix.mul_apply, metricEta_apply_sign, hn, mul_ite, ite_mul, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change v * (p l i * z j + z i * p l j) =
      p l i * (wardSign j * (v * z j)) * wardSign j + wardSign i * (p l j * (wardSign i * (v * z i)))
    calc
      _ = p l i * (wardSign j * wardSign j) * (v * z j) +
          (wardSign i * wardSign i) * (p l j * (v * z i)) := by rw [hsign, hsign]; ring
      _ = _ := by ring
  have htop (i : Index) : d Finset.univ i = 0 := by simp [d, derivativeMultiplier, hzero, minkowski]
  have hhalf : (constant t : WardJet ι) + constant t = 1 := by rw [← map_add, show t + t = 1 by norm_num [t], map_one]
  have hL := higher_density_ward k l α t htop hhalf hsg hh hg hV ξ hξ hφ hslot hEr
  rw [tree_eq_jetTree, jetTree]
  change jetLagrangianAt v α t 1 d U Finset.univ = 0
  exact (eval_canonical_density k v α U Finset.univ).symm.trans hL

/-- The all-arity statement for null signed screen modes used by the scattering trees. -/
theorem tree_screen_pureGauge (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : 3 ≤ Fintype.card ι) (hnull : ∀ a, minkowski (k a) (k a) = 0) (hzero : (∑ a, k a) = 0)
    (hmass : ∀ A : Finset ι, 2 ≤ A.card → A.card + 2 ≤ Fintype.card ι → squareMass k A ≠ 0)
    (hs : ∀ a, CovariantScreen (k a) (u a).1) (l : ι) (b : Index → ℂ) :
    tree c k (Function.update u l (gaugeTensor (k l) b, 0)) = 0 := by
  let G : Mode := (gaugeTensor (k l) b, 0)
  let v := Function.update u l G
  have hg : v l = (flatGauge (momentumCovector (k l)) b, 0) := by
    rw [show v l = G by simp [v]]
    rfl
  apply tree_pureGauge_of_free c k v hcard hzero hmass _ _ l b hg
  · intro a i j
    by_cases ha : a = l
    · subst a
      rw [hg]
      simp only [flatGauge, Matrix.of_apply]
      ring
    · rw [show v a = u a by simp [v, ha]]
      exact (hs a).1 i j
  · intro a
    by_cases ha : a = l
    · subst a
      exact seedEuler_pureGauge c k v l b hg
    · have he : v a = u a := by simp [v, ha]
      exact seedEuler_null c k v a (hnull a)
        (by rw [he]; exact (hs a).1)
        (by rw [he]; exact (hs a).2.1)
        (by rw [he]; exact (hs a).2.2)

/-- Five external labels for the 2 ↔ 3 marked trees. -/
theorem five_leg_tree_pureGauge (c : Constants) (k : PairIndex 2 3 → Four) (u : PairIndex 2 3 → Mode)
    (hnull : ∀ a, minkowski (k a) (k a) = 0) (hzero : (∑ a, k a) = 0)
    (hmass : ∀ A : Finset (PairIndex 2 3), 2 ≤ A.card → A.card ≤ 3 → squareMass k A ≠ 0)
    (hs : ∀ a, CovariantScreen (k a) (u a).1) (l : PairIndex 2 3) (b : Index → ℂ) :
    tree c k (Function.update u l (gaugeTensor (k l) b, 0)) = 0 := by
  apply tree_screen_pureGauge c k u (by decide) hnull hzero _ hs l b
  intro A hA hA'
  have hc : Fintype.card (PairIndex 2 3) = 5 := by decide
  exact hmass A hA (by omega)

/-- On the five-leg conserving shell, every triple transfer is the negative
of its complementary pair transfer. -/
theorem five_leg_tree_pureGauge_of_pairs (c : Constants) (k : PairIndex 2 3 → Four)
    (u : PairIndex 2 3 → Mode) (hnull : ∀ a, minkowski (k a) (k a) = 0)
    (hzero : (∑ a, k a) = 0)
    (hpair : ∀ A : Finset (PairIndex 2 3), A.card = 2 → squareMass k A ≠ 0)
    (hs : ∀ a, CovariantScreen (k a) (u a).1) (l : PairIndex 2 3) (b : Index → ℂ) :
    tree c k (Function.update u l (gaugeTensor (k l) b, 0)) = 0 := by
  apply five_leg_tree_pureGauge c k u hnull hzero _ hs l b
  intro A hA hA'
  by_cases ha : A.card = 2
  · exact hpair A ha
  · let B := Finset.univ \ A
    have hB : B.card = 2 := by
      dsimp [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
        show Fintype.card (PairIndex 2 3) = 5 by decide]
      omega
    have he := Finset.sum_sdiff (Finset.subset_univ A) (f := k)
    rw [hzero] at he
    have htot : (∑ a ∈ B, k a) = -(∑ a ∈ A, k a) := eq_neg_of_add_eq_zero_left he
    have hm (q : Four) : minkowski (-q) (-q) = minkowski q q := by
      simp [minkowski]
    have hz := hpair B hB
    rwa [squareMass, htot, hm, ← squareMass] at hz

end QG.Scalar.Scattering
