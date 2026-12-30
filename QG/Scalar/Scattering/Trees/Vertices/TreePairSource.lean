import QG.Scalar.Scattering.Trees.Vertices.TreePairEuler
import QG.Scalar.Scattering.Trees.Vertices.TreePairCurvatureIdentities

/-! The actual raised pair source is symmetric and conserved on the free equations. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jetSeed_pair_source_symm_conserved (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) (hA : A.card = 2) :
    let d := derivativeMultiplier k
    let E := jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1 d
    (∀ a ∈ A, ∀ i j, (u a).1 i j = (u a).1 j i) →
    (∀ a ∈ A, E (jetSeed u) {a} = 0) →
    (∀ i j, (E (jetSeed u) A).1 i j = (E (jetSeed u) A).1 j i) ∧
      (∀ j, (∑ i, d A i * (E (jetSeed u) A).1 i j) = 0) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
  intro d E hs hfree
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v ^ 2
  let g := jetMetric v (jetSeed u)
  let h := inverseMetricJet g
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ : Finset ι → ℂ := fun B => (jetSeed u B).2
  let R := jetRicci d Γ
  let T := jetGradProduct d φ
  have hd₀ (i : Index) : d ∅ i = 0 := by simp [d, derivativeMultiplier, minkowski]
  have hda (i : Index) : d {a, b} i = d {a} i + d {b} i := wardPair_multiplier_add k hab i
  have hmem_a : a ∈ ({a, b} : Finset ι) := by simp
  have hmem_b : b ∈ ({a, b} : Finset ι) := by simp
  have hg₀ : g ∅ = metricEta := by simp [g, jetMetric, jetSeed]
  have hh₀ : h ∅ = metricEta := inverseMetricJet_empty g
  have hg₁ (s : ι) : g {s} = v • (u s).1 := by simp [g, jetMetric, jetSeed]
  have hg₂ : g {a, b} = 0 := by
    have hneq (s : ι) : ({a, b} : Finset ι) ≠ {s} := by
      intro he
      have hc := congrArg Finset.card he
      simp [Finset.card_pair hab] at hc
    simp [g, jetMetric, jetSeed, hneq]
  have hgs (s : ι) (hm : s ∈ ({a, b} : Finset ι)) (i j : Index) : g {s} i j = g {s} j i := by
    rw [hg₁]
    simp only [Matrix.smul_apply, hs s hm i j]
  have hf (s : ι) (hm : s ∈ ({a, b} : Finset ι)) : linearEulerSymbol (d {s}) (u s) = 0 := by
    have he := hfree s hm
    change jetEulerAt _ _ _ _ (derivativeMultiplier k) (jetSeed u) {s} = 0 at he
    rw [jetEulerAt_singleton_symbol c k (jetSeed u) (by simp [jetSeed]) s
      (by simpa [jetSeed] using hs s hm)] at he
    simpa [jetSeed] using he
  have hric (s : ι) (hm : s ∈ ({a, b} : Finset ι)) : linearRicciSymbol (d {s}) (g {s}) = 0 := by
    rw [hg₁, linearRicciSymbol_smul, linearEulerSymbol_zero_ricci _ _ (hf s hm), smul_zero]
  have hφ (s : ι) (hm : s ∈ ({a, b} : Finset ι)) : waveSquare (d {s}) * φ {s} = 0 := by
    have he := congrArg Prod.snd (hf s hm)
    simpa [linearEulerSymbol, φ, jetSeed] using he
  have hΓ₀ := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd₀ g h
  have hR₀ : R ∅ = 0 := jetRicci_flat_empty d hd₀ Γ hΓ₀
  have hR₁ (s : ι) (hm : s ∈ ({a, b} : Finset ι)) : R {s} = 0 :=
    (jetRicci_flat_singleton d hd₀ g h hh₀ s (hgs s hm)).trans (hric s hm)
  have hT₀ : T ∅ = 0 := jetGradProduct_flat_empty d hd₀ φ
  have hT₁ (s : ι) : T {s} = 0 := jetGradProduct_flat_singleton d hd₀ φ s
  have hR₂ : R {a, b} = quadraticRicci (d {a}) (d {b}) (g {a}) (g {b}) :=
    jetRicci_ward_pair d hd₀ g hab hg₂ hda
  have hT₂ : T {a, b} = pairScalarGradient (d {a}) (d {b}) (φ {a}) (φ {b}) :=
    jetGradProduct_ward_pair d hd₀ φ hab
  have hRS (i j : Index) : R {a, b} i j = R {a, b} j i := by
    rw [hR₂]
    exact quadraticRicci_symm _ _ _ _ (hgs a hmem_a) (hgs b hmem_b) i j
  have hTS (i j : Index) : T {a, b} i j = T {a, b} j i := by
    rw [hT₂]
    exact pairScalarGradient_symm _ _ _ _ i j
  have hRD (j : Index) : flatDivergence (d {a, b}) (flatTraceReverse (R {a, b})) j = 0 := by
    rw [hR₂, funext hda, quadraticRicci_contracted_bianchi _ _ _ _ (hgs a hmem_a) (hgs b hmem_b),
      quadraticBianchiTerm_zero _ _ _ _ (hric b hmem_b),
      quadraticBianchiTerm_zero _ _ _ _ (hric a hmem_a), add_zero]
  have hTD (j : Index) : flatDivergence (d {a, b}) (flatTraceReverse (T {a, b})) j = 0 := by
    rw [hT₂, funext hda, pairScalarGradient_divergence]
    calc
      _ = (waveSquare (d {a}) * φ {a}) * d {b} j * φ {b} +
          (waveSquare (d {b}) * φ {b}) * d {a} j * φ {a} := by ring
      _ = 0 := by simp [hφ a hmem_a, hφ b hmem_b]
  have hEuler : (E (jetSeed u) {a, b}).1 =
      v • flatRaise (-α • flatTraceReverse (R {a, b}) + (2 : ℂ)⁻¹ • flatTraceReverse (T {a, b})) := by
    dsimp only [E, jetEulerAt]
    simp only [one_smul, one_mul]
    exact jetEuler_ward_pair v α g h R T hg₀ hh₀ hab hR₀ (hR₁ a hmem_a) (hR₁ b hmem_b)
      hT₀ (hT₁ a) (hT₁ b) _ _ (volumeFactorJetWithHalf_empty _ _)
  constructor
  · intro i j
    rw [hEuler]
    exact wardPair_raised_symm _ _ _ _ hRS hTS i j
  · intro j
    rw [hEuler]
    exact wardPair_raised_divergence _ _ _ _ _ hRD hTD j

theorem jetPartialTree_pair_stationary_of_free_seed (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) (hA : A.card = 2) (hn : squareMass k A ≠ 0) :
    let d := derivativeMultiplier k
    let α := 2 / (c.vertex : ℂ) ^ 2
    let w := fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)
    let E := jetEulerAt (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d
    (∀ a ∈ A, ∀ i j, (u a).1 i j = (u a).1 j i) →
    (∀ a ∈ A, E (jetSeed u) {a} = 0) →
    E (jetPartialTree (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d w u 1) A = 0 := by
  intro d α w E hs hfree
  obtain ⟨hS, hD⟩ := jetSeed_pair_source_symm_conserved c k u A hA hs hfree
  exact jetPartialTree_pair_stationary c k u A hA hn hS hD

/-- The first canonical tree correction solves the full pair equation for
signed null scalar or transverse traceless modes and pure metric gauge modes. -/
theorem jetPartialTree_pair_stationary_of_null_or_gauge (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) (hA : A.card = 2) (hn : squareMass k A ≠ 0) :
    let d := derivativeMultiplier k
    let α := 2 / (c.vertex : ℂ) ^ 2
    let w := fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)
    let E := jetEulerAt (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d
    (∀ a ∈ A, (∀ i j, (u a).1 i j = (u a).1 j i) ∧
      minkowski (k a) (k a) = 0 ∧ flatTrace (u a).1 = 0 ∧
      (∀ j, (∑ i, (at4 (k a) i : ℂ) * (u a).1 i j) = 0) ∨
      (∃ b, u a = (flatGauge (momentumCovector (k a)) b, 0))) →
    E (jetPartialTree (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d w u 1) A = 0 := by
  intro d α w E hm
  apply jetPartialTree_pair_stationary_of_free_seed c k u A hA hn
  · intro a ha i j
    rcases hm a ha with h | ⟨b, hb⟩
    · exact h.1 i j
    · rw [hb]
      simp only [flatGauge, Matrix.of_apply]
      ring
  · intro a ha
    rcases hm a ha with h | ⟨b, hb⟩
    · exact seedEuler_null c k u a h.2.1 h.1 h.2.2.1 h.2.2.2
    · exact seedEuler_pureGauge c k u a b hb

end QG.Scalar.Scattering
