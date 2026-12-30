import QG.Scalar.Scattering.Trees.Vertices.FourScalarPairConnection
import QG.Scalar.Scattering.Trees.Vertices.FourScalarCubicBox
import QG.Scalar.Scattering.Trees.Vertices.TreeWardMomentum

/-! The cubic scalar Euler coefficient as the sum of its three pair exchanges. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def scalarExchange (c : Constants) (k : ι → Four) (a b l : ι) : ℂ :=
  let d := derivativeMultiplier k
  (-(c.vertex : ℂ)^2) / (squareMass k {a,b} : ℂ) *
    (wardDot (d {l}) (d {a}) * wardDot (d {l}) (d {b}))

private theorem contract_pairGradient (w : ℂ) (p q f : Index → ℂ) :
    (∑ i, ∑ j, (-flatRaise (w • pairScalarGradient p q 1 1)) i j * (f i * f j)) =
      -(2 * w) * (wardDot f p * wardDot f q) := by
  have h (i j : Index) :
      (-flatRaise (w • pairScalarGradient p q 1 1)) i j * (f i * f j) =
        -w * ((wardSign i * f i * p i) * (wardSign j * f j * q j) +
          (wardSign i * f i * q i) * (wardSign j * f j * p j)) := by
    simp only [Matrix.neg_apply, flatRaise_apply, Matrix.smul_apply, smul_eq_mul,
      pairScalarGradient, Matrix.of_apply, mul_one]
    ring
  have he (P Q : Index → ℂ) :
      (∑ i, ∑ j, -w * (P i * Q j)) = -w * ((∑ i, P i) * ∑ j, Q j) := by
    calc
      _ = ∑ i, (-w * P i) * ∑ j, Q j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  simp only [h, mul_add, Finset.sum_add_distrib]
  rw [he, he]
  unfold wardDot
  ring

set_option maxHeartbeats 1000000 in
theorem scalar_wardEuler_triple (c₀ : Constants) (k : ι → Four)
    (hnull : ∀ a, minkowski (k a) (k a) = 0) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (wardEuler c₀ k (wardPartial c₀ k (fun _ => scalarMode) 1) {a,b,c}).2 =
      scalarExchange c₀ k a b c + scalarExchange c₀ k a c b + scalarExchange c₀ k b c a := by
  let d := derivativeMultiplier k
  let v : ℂ := c₀.vertex
  let U := wardPartial c₀ k (fun _ => scalarMode) 1
  let g := jetMetric v U
  let h := inverseMetricJet g
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ : Finset ι → ℂ := fun A => (U A).2
  let B := jetBox d h Γ φ
  let V := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (metricDeterminantJet g)
  have hd₀ (i : Index) : d ∅ i = 0 := by simp [d, derivativeMultiplier, minkowski]
  have hg₁ (x : ι) : g {x} = 0 := by simp [g, jetMetric, U, wardPartial_atSingleton, scalarMode]
  have hh₀ : h ∅ = metricEta := inverseMetricJet_empty g
  have hh₁ (x : ι) : h {x} = 0 := by
    rw [show h {x} = inverseMetricJet g {x} from rfl, inverseMetricJet_ward_singleton g, hg₁]
    simp [flatRaise]
  have hΓ₀ (x i j : Index) : Γ x i j ∅ = 0 := jetChristoffel_flat_empty _ _ hd₀ _ _ _ _ _
  have hΓ₁ (t : ι) (x i j : Index) : Γ x i j {t} = 0 := by
    rw [show Γ x i j {t} = jetChristoffel _ d g h x i j {t} from rfl,
      jetChristoffel_flat_singleton _ _ hd₀ _ _ hh₀, hg₁]
    simp
  have hφ (A : Finset ι) : φ A = if A.card = 1 then 1 else 0 :=
    scalar_wardPartial_scalar c₀ k A
  have hq (x : ι) : waveSquare (d {x}) = 0 := by
    simp [d, waveSquare_derivativeMultiplier, squareMass, hnull x]
  have hB₀ : B ∅ = 0 := jetBox_flat_empty d hd₀ h Γ φ
  have hB₁ (x : ι) : B {x} = 0 := by
    rw [show B {x} = jetBox d h Γ φ {x} from rfl, jetBox_flat_singleton d hd₀ h hh₀ Γ hΓ₀, hq, zero_mul]
  have hB₂ {x y : ι} (hxy : x ≠ y) : B {x,y} = 0 := by
    unfold B jetBox
    simp [wardJetMul_pair _ _ hxy, wardJetMul_singleton, wardJetMul_empty, jetD, hφ,
      Finset.card_pair hxy, hΓ₀, hΓ₁, hh₁]
  have hg₂ {x y : ι} (hxy : x ≠ y) :
      g {x,y} = (v * ((((squareMass k {x,y})⁻¹ : ℝ) : ℂ) * (v * 2⁻¹))) •
        pairScalarGradient (d {x}) (d {y}) 1 1 := by
    change jetMetric v (wardPartial c₀ k (fun _ => scalarMode) 1) {x,y} = _
    simp only [jetMetric, Finset.insert_ne_empty, ite_false, zero_add,
      scalar_wardPartial_pair c₀ k hxy, smul_smul]
    rfl
  have hcontract {x y : ι} (hxy : x ≠ y) (l : Index) :
      (∑ i, ∑ j, (metricEta : CTensor) i j * Γ l i j {x,y}) = 0 := by
    rw [contracted_jetChristoffel_flat_pair d hd₀ g hxy (hg₁ x) (hg₁ y)]
    · rw [hg₂ hxy, deDonderSymbol_smul, show d {x,y} = fun i => d {x} i + d {y} i from funext (wardPair_multiplier_add k hxy),
        scalar_gradient_deDonder _ _ (hq x) (hq y)]
      simp
    · intro i j
      rw [hg₂ hxy]
      simp only [Matrix.smul_apply, pairScalarGradient_symm _ _ _ _ i j]
  have hterm {x y : ι} (hxy : x ≠ y) (l : ι) :
      (∑ i, ∑ j, h {x,y} i j * (d {l} i * d {l} j)) = scalarExchange c₀ k x y l := by
    rw [show h {x,y} = inverseMetricJet g {x,y} from rfl, inverseMetricJet_flat_pair g hxy (hg₁ x) (hg₁ y), hg₂ hxy, contract_pairGradient]
    simp only [scalarExchange, Complex.ofReal_inv]
    ring
  have hz (x y l : ι) (hxy : x ≠ y) :
      (∑ i, ∑ j, ∑ z, (((metricEta : CTensor) i j) * Γ z i j {x,y}) * d {l} z) = 0 := by
    let f (i j z : Index) := ((metricEta : CTensor) i j * Γ z i j {x,y}) * d {l} z
    change (∑ i, ∑ j, ∑ z, f i j z) = 0
    calc
      _ = ∑ i, ∑ z, ∑ j, f i j z := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ z, ∑ i, ∑ j, f i j z := Finset.sum_comm
      _ = ∑ z, (∑ i, ∑ j, (metricEta : CTensor) i j * Γ z i j {x,y}) * d {l} z := by
        simp only [f, Finset.sum_mul]
      _ = 0 := by simp [hcontract hxy]
  simp only [wardEuler, jetEulerAt, jetEuler, one_mul]
  change jetMul V B {a,b,c} = _
  rw [wardJetMul_triple V B hab hac hbc, hB₀, hB₁, hB₁, hB₁, hB₂ hab, hB₂ hac,
    hB₂ hbc, show V ∅ = 1 from volumeFactorJetWithHalf_empty _ _]
  simp only [one_mul, mul_zero, add_zero]
  rw [show B {a,b,c} = _ from jetBox_triple_of_singleton_scalar d h Γ φ hφ hh₀ hh₁ hΓ₀ hΓ₁ hab hac hbc]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  simp only [← mul_assoc (a := (metricEta : CTensor) _ _) (b := Γ _ _ _ _),
    hz a b c hab, hz a c b hac, hz b c a hbc, add_zero, sub_zero]
  simp only [hterm hab c, hterm hac b, hterm hbc a]

end QG.Scalar.Scattering
