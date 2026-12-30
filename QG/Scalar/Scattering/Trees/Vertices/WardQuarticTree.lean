import QG.Scalar.Scattering.Trees.Vertices.WardQuarticDensity
import QG.Scalar.Scattering.Trees.Vertices.TreePairSource
import QG.Scalar.Scattering.PhaseSpace.PairBoostedPole

/-! The four-leg pure-gauge cancellation for the canonical Einstein–scalar tree. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel WardJet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem jetEulerAt_empty_zero (c : Constants) (k : ι → Four) (u : Finset ι → Mode) :
    jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) u ∅ = 0 := by
  let g := jetMetric (c.vertex : ℂ) u
  let h := inverseMetricJet g
  let d := derivativeMultiplier k
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ := fun B => (u B).2
  have hd (i : Index) : d ∅ i = 0 := by simp [d, derivativeMultiplier, minkowski]
  have hΓ := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd g h
  have hR := jetRicci_flat_empty d hd Γ hΓ
  have hT := jetGradProduct_flat_empty d hd φ
  have hb := jetBox_flat_empty d hd h Γ φ
  change jetEuler _ _ _ g h (fun B => 1 • jetRicci d Γ B) (fun B => 1 • jetGradProduct d φ B)
    _ (fun B => 1 * jetBox d h Γ φ B) ∅ = _
  simp [jetEuler, jetTraceAdjust, jetTrace, wardJetMatrixMul_empty, wardJetMatrixScale_empty,
    wardJetMul_empty, hR, hT, hb]

private theorem jetSeed_symm (u : ι → Mode) (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (A : Finset ι) : (jetSeed u A).1ᵀ = (jetSeed u A).1 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, jetSeed, Prod.fst_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp [hs]

omit [Fintype ι] in
omit [DecidableEq ι] in
private theorem wardQuartic_deDonder_symm (t p : ℂ) (u : Mode) (hs : u.1ᵀ = u.1) :
    (jetDeDonder t p u).1ᵀ = (jetDeDonder t p u).1 := by
  simp only [jetDeDonder, Prod.smul_fst, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, metricEta_transpose, hs]
  rw [mul_assoc]

/-- Four square-free legs at zero total transfer. All singleton inputs satisfy
the free Euler equation, and every pair transfer is non-null. -/
theorem tree_quartic_pureGauge_of_free (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : Fintype.card ι = 4) (hzero : (∑ a, k a) = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0)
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
  let w (A : Finset ι) : ℂ := ((squareMass k A)⁻¹ : ℝ)
  let U := jetPartialTree v α t 1 d w u 1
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
  have hU₀ : U ∅ = 0 := by simp [U, jetPartialTree, jetSeed]
  have hU₁ (a : ι) : U {a} = u a := by simp [U, jetPartialTree, jetSeed]
  have hUs (A : Finset ι) : (U A).1ᵀ = (U A).1 := by
    change ((jetSeed u A + if A.card = 2 then jetDeDonder t (w A) (E (jetSeed u) A) else 0) : Mode).1ᵀ = _
    dsimp only [U, jetPartialTree]
    by_cases ha : A.card = 2
    · have hS := (jetSeed_pair_source_symm_conserved c k u A ha
        (fun a _ => hs a) (fun a _ => hfree a)).1
      have ht : (E (jetSeed u) A).1ᵀ = (E (jetSeed u) A).1 :=
        Matrix.ext fun i j => hS j i
      simp only [ite_eq_left ha, Prod.fst_add, Matrix.transpose_add, jetSeed_symm u hs,
        wardQuartic_deDonder_symm t (w A) (E (jetSeed u) A) ht]
      rfl
    · simp only [ite_eq_right ha, add_zero, jetSeed_symm u hs]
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
  have hh : h * g = 1 := matrixOfCoefficients_inverse_left G hG₀
  have hg : g * h = 1 := mul_eq_one_comm.mp hh
  have hV : V * V = -g.det := by
    have he := (atOrigin (ι := ι)).map_det g
    change g.det ∅ = (matrixAtSlot ∅ g).det at he
    rw [matrixAtSlot_ofCoefficients, hG₀] at he
    have hd : g.det ∅ = -1 := he.trans det_eta
    have hds : (fun A => g.det A) = metricDeterminantJet G := funext (matrixOfCoefficients_det G)
    have hsqr := volume_square g.det hd
    rw [hds] at hsqr
    exact hsqr
  have hE (A : Finset ι) (hA : A.card ≤ 2) : E U A = 0 := by
    by_cases h₂ : A.card = 2
    · exact jetPartialTree_pair_stationary_of_free_seed c k u A h₂ (hpair A h₂)
        (fun a _ => hs a) (fun a _ => hfree a)
    · by_cases h₀ : A = ∅
      · subst A
        exact jetEulerAt_empty_zero c k U
      · have h₁ : A.card = 1 := by
          have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀)
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h₁
        have hsa : ∀ i j, (U {a}).1 i j = (U {a}).1 j i := by
          rw [hU₁]
          exact hs a
        rw [show E U {a} = jetEulerAt v α t 1 d U {a} from rfl,
          jetEulerAt_singleton_symbol c k U hU₀ a hsa, hU₁ a]
        have he := hfree a
        rwa [jetEulerAt_singleton_symbol c k (jetSeed u) (by simp [jetSeed]) a
          (by simpa [jetSeed] using hs a), show jetSeed u {a} = u a by simp [jetSeed]] at he
  have hEr (A : Finset ι) (hA : A.card ≤ 2) :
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
  have hL := quartic_density_ward k l α t hcard htop hhalf hsg hh hg hV ξ hξ hφ hslot hEr
  rw [tree_eq_jetTree, jetTree, hcard]
  change jetLagrangianAt v α t 1 d U Finset.univ = 0
  exact (eval_canonical_density k v α U Finset.univ).symm.trans hL

/-- The canonical Ward cancellation for the screen representatives used by
the boosted four-leg pole estimate. -/
theorem canonical_fourLegTreeWard (c : Constants) : FourLegTreeWard c := by
  intro k u hnull hzero hpair hs l b _
  let G : Mode := (gaugeTensor (k l) b, 0)
  let v := Function.update u l G
  have hg : v l = (flatGauge (momentumCovector (k l)) b, 0) := by
    rw [show v l = G by simp [v]]
    rfl
  apply tree_quartic_pureGauge_of_free c k v (by decide) hzero hpair _ _ l b hg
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

end QG.Scalar.Scattering
