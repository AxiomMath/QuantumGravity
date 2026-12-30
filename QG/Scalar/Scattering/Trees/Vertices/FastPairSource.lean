import QG.Scalar.Scattering.Trees.Vertices.FivePropagatorPolynomial
import QG.Scalar.Scattering.Trees.Vertices.TreePairEuler

/-! The metric and scalar numerators of the first canonical pair correction. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

private theorem pairConnection_contract_zero (p : Index → ℂ) (H : CTensor)
    (hs : ∀ i j, H i j = H j i) (ht : flatTrace H = 0)
    (hd : ∀ j, flatDivergence p H j = 0) (l : Index) :
    (∑ i, wardSign i * pairConnection p H l i i) = 0 := by
  calc
    _ = ((2 : ℂ)⁻¹ * wardSign l) *
        (2 * flatDivergence p H l - p l * flatTrace H) := by
      simp only [flatDivergence, flatTrace, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold pairConnection
      rw [hs l i]
      ring
    _ = 0 := by rw [hd, ht]; ring

private theorem pairConnection_scalar_contract_zero (p q : Index → ℂ) (H : CTensor)
    (hs : ∀ i j, H i j = H j i) (ht : flatTrace H = 0)
    (hd : ∀ j, flatDivergence p H j = 0) :
    (∑ i, ∑ j, (metricEta : CTensor) i j * ∑ l, pairConnection p H l i j * q l) = 0 := by
  rw [contract_metricEta]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, pairConnection_contract_zero p H hs ht hd, zero_mul,
    Finset.sum_const_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem pairSeed_at_pair (u : ι → Mode) {a b : ι} (hab : a ≠ b) :
    jetSeed u {a,b} = 0 := by
  have hne (s : ι) : ({a,b} : Finset ι) ≠ {s} := by
    intro he
    have hc := congrArg Finset.card he
    simp [Finset.card_pair hab] at hc
  simp [jetSeed, hne]

private theorem pairSeed_singleton_linear (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hfree : ∀ l, wardEuler c k (jetSeed u) {l} = 0)
    (hs : ∀ l i j, (u l).1 i j = (u l).1 j i) (l : ι) :
    linearEulerSymbol (derivativeMultiplier k {l}) (u l) = 0 := by
  have he := hfree l
  change jetEulerAt _ _ _ _ (derivativeMultiplier k) (jetSeed u) {l} = 0 at he
  rw [jetEulerAt_singleton_symbol c k (jetSeed u) (by simp [jetSeed]) l
    (by simpa [jetSeed] using hs l)] at he
  simpa [jetSeed] using he

/-- At the first pair the double trace reversal cancels, leaving the quadratic
Ricci and scalar stress coefficients as a metric with lower indices. -/
theorem pairSeedNumerator_metric (c : Constants) (k : ι → Four) (u : ι → Mode)
    {a b : ι} (hab : a ≠ b)
    (hfree : ∀ l, wardEuler c k (jetSeed u) {l} = 0)
    (hs : ∀ l i j, (u l).1 i j = (u l).1 j i)
    (_ht : ∀ l, flatTrace (u l).1 = 0)
    (_hd : ∀ l j, flatDivergence (derivativeMultiplier k {l}) (u l).1 j = 0) :
    let p := derivativeMultiplier k {a}
    let q := derivativeMultiplier k {b}
    let v : ℂ := c.vertex
    let H := v • (u a).1
    let K := v • (u b).1
    (pairSeedNumerator c k u {a,b}).1 =
      v • ((-(2 / v ^ 2)) • quadraticRicci p q H K +
        (2 : ℂ)⁻¹ • pairScalarGradient p q (u a).2 (u b).2) := by
  dsimp only
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v ^ 2
  let d := derivativeMultiplier k
  let g := jetMetric v (jetSeed u)
  let h := inverseMetricJet g
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ (B : Finset ι) := (jetSeed u B).2
  let R := jetRicci d Γ
  let T := jetGradProduct d φ
  have hd₀ (i : Index) : d ∅ i = 0 := by simp [d, derivativeMultiplier, minkowski]
  have hg₀ : g ∅ = metricEta := by simp [g, jetMetric, jetSeed]
  have hh₀ : h ∅ = metricEta := inverseMetricJet_empty g
  have hg₁ (l : ι) : g {l} = v • (u l).1 := by simp [g, jetMetric, jetSeed]
  have hg₂ : g {a,b} = 0 := by simp [g, jetMetric, pairSeed_at_pair u hab]
  have hR₀ : R ∅ = 0 :=
    jetRicci_flat_empty d hd₀ Γ (jetChristoffel_flat_empty _ d hd₀ g h)
  have hR₁ (l : ι) : R {l} = 0 := by
    have hgs (i j : Index) : g {l} i j = g {l} j i := by
      rw [hg₁]
      simp only [Matrix.smul_apply, hs l i j]
    rw [show R {l} = jetRicci d Γ {l} from rfl,
      jetRicci_flat_singleton d hd₀ g h hh₀ l hgs, hg₁, linearRicciSymbol_smul,
      linearEulerSymbol_zero_ricci _ _ (pairSeed_singleton_linear c k u hfree hs l), smul_zero]
  have hR₂ : R {a,b} = quadraticRicci (d {a}) (d {b}) (v • (u a).1) (v • (u b).1) := by
    rw [show R {a,b} = jetRicci d Γ {a,b} from rfl,
      jetRicci_ward_pair d hd₀ g hab hg₂ (wardPair_multiplier_add k hab), hg₁, hg₁]
  have hT₂ : T {a,b} = pairScalarGradient (d {a}) (d {b}) (u a).2 (u b).2 := by
    rw [show T {a,b} = jetGradProduct d φ {a,b} from rfl, jetGradProduct_ward_pair d hd₀ φ hab]
    simp [φ, jetSeed]
  have hEuler : (wardEuler c k (jetSeed u) {a,b}).1 =
      v • flatRaise (-α • flatTraceReverse (R {a,b}) + (2 : ℂ)⁻¹ • flatTraceReverse (T {a,b})) := by
    dsimp only [wardEuler, jetEulerAt]
    simp only [one_smul, one_mul]
    exact jetEuler_ward_pair v α g h R T hg₀ hh₀ hab hR₀ (hR₁ a) (hR₁ b)
      (jetGradProduct_flat_empty d hd₀ φ) (jetGradProduct_flat_singleton d hd₀ φ a)
      (jetGradProduct_flat_singleton d hd₀ φ b) _ _ (volumeFactorJetWithHalf_empty _ _)
  simp only [pairSeedNumerator, Finset.card_pair hab, ite_true, jetDeDonder_symbol, one_smul]
  rw [hEuler, flatRaise_smul, flatRaise_involution, flatTraceReverse_smul, add_comm, neg_smul,
    ← sub_eq_add_neg, flatTraceReverse_sub, flatTraceReverse_smul, flatTraceReverse_smul,
    flatTraceReverse_involution, flatTraceReverse_involution, hR₂, hT₂, sub_eq_add_neg, ← neg_smul,
    add_comm]

/-- The scalar pair source consists of the two inverse-metric corrections.
The contracted linear connections vanish by the trace and divergence equations. -/
theorem pairSeedNumerator_scalar (c : Constants) (k : ι → Four) (u : ι → Mode)
    {a b : ι} (hab : a ≠ b)
    (hfree : ∀ l, wardEuler c k (jetSeed u) {l} = 0)
    (hs : ∀ l i j, (u l).1 i j = (u l).1 j i)
    (ht : ∀ l, flatTrace (u l).1 = 0)
    (hd : ∀ l j, flatDivergence (derivativeMultiplier k {l}) (u l).1 j = 0) :
    let p := derivativeMultiplier k {a}
    let q := derivativeMultiplier k {b}
    let v : ℂ := c.vertex
    let H := v • (u a).1
    let K := v • (u b).1
    (pairSeedNumerator c k u {a,b}).2 =
      -(∑ i, ∑ j, flatRaise H i j * q i * q j) * (u b).2 -
        (∑ i, ∑ j, flatRaise K i j * p i * p j) * (u a).2 := by
  dsimp only
  let v : ℂ := c.vertex
  let d := derivativeMultiplier k
  let g := jetMetric v (jetSeed u)
  let h := inverseMetricJet g
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ (B : Finset ι) := (jetSeed u B).2
  let B := jetBox d h Γ φ
  let vol := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (metricDeterminantJet g)
  have hd₀ (i : Index) : d ∅ i = 0 := by simp [d, derivativeMultiplier, minkowski]
  have hh₀ : h ∅ = metricEta := inverseMetricJet_empty g
  have hg₁ (l : ι) : g {l} = v • (u l).1 := by simp [g, jetMetric, jetSeed]
  have hφ₁ (l : ι) : φ {l} = (u l).2 := by simp [φ, jetSeed]
  have hφ₂ : φ {a,b} = 0 := by simp [φ, pairSeed_at_pair u hab]
  have hΓ₀ (l i j : Index) : Γ l i j ∅ = 0 := jetChristoffel_flat_empty _ d hd₀ g h l i j
  have hΓ₁ (s : ι) (l i j : Index) : Γ l i j {s} = pairConnection (d {s}) (g {s}) l i j :=
    jetChristoffel_flat_singleton _ d hd₀ g h hh₀ s l i j
  have hB₀ : B ∅ = 0 := jetBox_flat_empty d hd₀ h Γ φ
  have hB₁ (l : ι) : B {l} = 0 := by
    rw [show B {l} = jetBox d h Γ φ {l} from rfl,
      jetBox_flat_singleton d hd₀ h hh₀ Γ hΓ₀ φ l, hφ₁]
    exact congrArg Prod.snd (pairSeed_singleton_linear c k u hfree hs l)
  have hcontract (s t : ι) :
      (∑ i, ∑ j, (metricEta : CTensor) i j * ∑ l, Γ l i j {s} * (d {t} l * φ {t})) = 0 := by
    simp only [hΓ₁]
    apply pairConnection_scalar_contract_zero
    · intro i j
      rw [hg₁]
      simp only [Matrix.smul_apply, hs s i j]
    · rw [hg₁, flatTrace_smul, ht, mul_zero]
    · intro j
      rw [hg₁, flatDivergence_smul, hd, mul_zero]
  have hB₂ : B {a,b} =
      -(∑ i, ∑ j, flatRaise (g {a}) i j * d {b} i * d {b} j) * φ {b} -
        (∑ i, ∑ j, flatRaise (g {b}) i j * d {a} i * d {a} j) * φ {a} := by
    have hh₁ (s : ι) : h {s} = -flatRaise (g {s}) := inverseMetricJet_ward_singleton g s
    have hslots : B {a,b} = ∑ i, ∑ j, (
        (metricEta : CTensor) i j * (-(∑ l, Γ l i j {a} * (d {b} l * φ {b})) -
          (∑ l, Γ l i j {b} * (d {a} l * φ {a}))) +
        (-flatRaise (g {a}) i j) * (d {b} i * (d {b} j * φ {b})) +
        (-flatRaise (g {b}) i j) * (d {a} i * (d {a} j * φ {a}))) := by
      simp only [B, jetBox, wardJetMul_pair _ _ hab, wardJetMul_singleton, wardJetMul_empty,
        jetD, hd₀, hΓ₀, hφ₂, hh₀, hh₁, Matrix.neg_apply, zero_mul, mul_zero, add_zero,
        zero_add, Finset.sum_const_zero, sub_zero, zero_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_add_distrib]
      ring
    rw [hslots]
    simp only [mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, hcontract, neg_zero, sub_zero, zero_add, neg_mul]
    simp only [← mul_assoc, ← Finset.sum_mul, sub_eq_add_neg]
  simp only [pairSeedNumerator, Finset.card_pair hab, ite_true, jetDeDonder_symbol, one_smul]
  change jetMul vol (fun A => 1 * B A) {a,b} = _
  simp only [one_mul]
  rw [wardJetMul_pair _ _ hab, hB₀, hB₁ a, hB₁ b,
    show vol ∅ = 1 from volumeFactorJetWithHalf_empty _ _, mul_zero, add_zero, one_mul,
    hB₂, hg₁, hg₁, hφ₁, hφ₁]
  simp [d, v]

end QG.Scalar.Scattering
