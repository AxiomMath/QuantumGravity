import QG.Scalar.Scattering.Trees.Vertices.TreePairCurvature

/-! Extract the quadratic curvature and scalar gradient from the finite evaluator. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

private theorem powerset_ward_singleton (a : ι) : ({a} : Finset ι).powerset = {∅, {a}} := by
  ext B
  simp [Finset.subset_singleton_iff]

theorem wardPairConvolution {M N P : Type} [AddCommMonoid P]
    (op : M → N → P) (f : Finset ι → M) (g : Finset ι → N) {a b : ι} (hab : a ≠ b) :
    (∑ B ∈ ({a, b} : Finset ι).powerset, op (f B) (g ({a, b} \ B))) =
      op (f ∅) (g {a, b}) + op (f {a}) (g {b}) + op (f {b}) (g {a}) + op (f {a, b}) (g ∅) := by
  have hps : ({a, b} : Finset ι).powerset = {∅, {a}, {b}, {a, b}} := by
    rw [Finset.powerset_insert, powerset_ward_singleton]
    ext B
    simp [Finset.image_insert, or_left_comm]
  have hne : ({a, b} : Finset ι) ≠ {b} := by
    intro h
    have he := congrArg Finset.card h
    simp [Finset.card_pair hab] at he
  have hne' : ({a, b} : Finset ι) ≠ {a} := by
    intro h
    have he := congrArg Finset.card h
    simp [Finset.card_pair hab] at he
  have hne₀ : (∅ : Finset ι) ≠ {a, b} := (Finset.insert_ne_empty _ _).symm
  rw [hps, Finset.sum_insert (by simp [hne₀]), Finset.sum_insert (by simp [hab, hne'.symm]),
    Finset.sum_pair hne.symm]
  have he : ({a, b} : Finset ι).erase b = {a} := by simp [Finset.erase_insert_of_ne hab]
  simp [Finset.sdiff_singleton_eq_erase, hab, he, add_assoc]

theorem wardJetMul_pair (f g : Finset ι → ℂ) {a b : ι} (hab : a ≠ b) :
    jetMul f g {a, b} = f ∅ * g {a, b} + f {a} * g {b} + f {b} * g {a} + f {a, b} * g ∅ :=
  wardPairConvolution (· * ·) f g hab

theorem wardJetMatrixMul_pair (f g : JetTensor ι ℂ) {a b : ι} (hab : a ≠ b) :
    jetMatrixMul f g {a, b} = f ∅ * g {a, b} + f {a} * g {b} + f {b} * g {a} + f {a, b} * g ∅ :=
  wardPairConvolution (· * ·) f g hab

theorem wardJetMatrixScale_pair (f : Finset ι → ℂ) (g : JetTensor ι ℂ) {a b : ι} (hab : a ≠ b) :
    jetMatrixScale f g {a, b} = f ∅ • g {a, b} + f {a} • g {b} + f {b} • g {a} + f {a, b} • g ∅ :=
  wardPairConvolution (· • ·) f g hab

theorem inverseMetricJet_ward_singleton (g : JetTensor ι ℂ) (a : ι) :
    inverseMetricJet g {a} = -flatRaise (g {a}) := by
  rw [inverseMetricJet_nonempty g {a} (by simp)]
  have hsub : ({a} : Finset ι).ssubsets = {∅} := by
    ext B
    simp only [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne, Finset.subset_singleton_iff,
      Finset.mem_singleton]
    aesop
  simp only [hsub, Finset.sum_singleton, Finset.sdiff_empty, inverseMetricJet_empty, neg_mul, flatRaise]

theorem jetChristoffel_ward_pair (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (g : JetTensor ι ℂ) {a b : ι} (hab : a ≠ b) (hg : g {a, b} = 0) (l i j : Index) :
    jetChristoffel (2 : ℂ)⁻¹ d g (inverseMetricJet g) l i j {a, b} =
      quadraticConnection (d {a}) (d {b}) (g {a}) (g {b}) l i j := by
  simp only [jetChristoffel, wardJetMul_pair _ _ hab, jetD, hd, zero_mul, hg, Matrix.zero_apply,
    add_zero, sub_self, mul_zero, zero_add, inverseMetricJet_ward_singleton, Matrix.neg_apply,
    flatRaise_apply, quadraticConnection, pairConnection, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem jetRicci_ward_pair (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (g : JetTensor ι ℂ) {a b : ι} (hab : a ≠ b) (hg : g {a, b} = 0)
    (hadd : ∀ i, d {a, b} i = d {a} i + d {b} i) :
    jetRicci d (jetChristoffel (2 : ℂ)⁻¹ d g (inverseMetricJet g)) {a, b} =
      quadraticRicci (d {a}) (d {b}) (g {a}) (g {b}) := by
  ext i j
  simp only [jetRicci, jetD, Matrix.of_apply, wardJetMul_pair _ _ hab,
    jetChristoffel_flat_empty _ _ hd, jetChristoffel_flat_singleton _ _ hd _ _ (inverseMetricJet_empty g),
    jetChristoffel_ward_pair d hd g hab hg, hadd, zero_mul, mul_zero, zero_add, add_zero,
    quadraticRicci, pairConnection]

def pairScalarGradient (p q : Index → ℂ) (f g : ℂ) : CTensor :=
  Matrix.of fun i j => (p i * f) * (q j * g) + (q i * g) * (p j * f)

theorem jetGradProduct_ward_pair (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (φ : Finset ι → ℂ) {a b : ι} (hab : a ≠ b) :
    jetGradProduct d φ {a, b} = pairScalarGradient (d {a}) (d {b}) (φ {a}) (φ {b}) := by
  ext i j
  simp [jetGradProduct, wardJetMul_pair _ _ hab, jetD, hd, pairScalarGradient]

theorem pairScalarGradient_symm (p q : Index → ℂ) (f g : ℂ) (i j : Index) :
    pairScalarGradient p q f g i j = pairScalarGradient p q f g j i := by
  simp only [pairScalarGradient, Matrix.of_apply]
  ring

/-- Flat divergence of the trace-adjusted mixed scalar gradient. -/
theorem pairScalarGradient_divergence (p q : Index → ℂ) (f g : ℂ) (j : Index) :
    flatDivergence (fun i => p i + q i) (flatTraceReverse (pairScalarGradient p q f g)) j =
      (waveSquare p * q j + waveSquare q * p j) * f * g := by
  rw [flatTraceReverse, flatDivergence_sub, flatDivergence_smul, flatDivergence_eta]
  simp only [flatDivergence, flatTrace, pairScalarGradient, Matrix.of_apply, waveSquare,
    Finset.sum_mul, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end QG.Scalar.Scattering
