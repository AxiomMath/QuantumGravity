import QG.Scalar.Scattering.Trees.Vertices.FourScalarPairField

/-! Pair inverse metric and contraction of the pair connection. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

theorem inverseMetricJet_flat_pair (g : JetTensor ι ℂ)
    {a b : ι} (hab : a ≠ b) (ha : g {a} = 0) (hb : g {b} = 0) :
    inverseMetricJet g {a,b} = -flatRaise (g {a,b}) := by
  rw [inverseMetricJet_nonempty g {a,b} (by simp)]
  have hs : ({a,b} : Finset ι).ssubsets = {∅, {a}, {b}} := by
    have hps : ({a,b} : Finset ι).powerset = {∅, {a}, {b}, {a,b}} := by
      rw [Finset.powerset_insert, show ({b} : Finset ι).powerset = {∅, {b}} by
        ext C; simp [Finset.subset_singleton_iff]]
      ext C
      simp [Finset.image_insert, or_left_comm]
    have hn (l : ι) : ({a,b} : Finset ι) ≠ {l} := by
      intro h
      have h' := congrArg Finset.card h
      simp [Finset.card_pair hab] at h'
    ext C
    simp only [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne, ← Finset.mem_powerset, hps,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h | h | h, hn'⟩ <;> aesop
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, (Finset.insert_ne_empty _ _).symm⟩
      · exact ⟨Or.inr (Or.inl rfl), (hn a).symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), (hn b).symm⟩
  rw [hs, Finset.sum_insert (by simp), Finset.sum_pair (by simp [hab])]
  have he : ({a,b} : Finset ι).erase b = {a} := by simp [Finset.erase_insert_of_ne hab]
  simp [Finset.sdiff_singleton_eq_erase, he, hab, ha, hb, inverseMetricJet_empty, flatRaise, neg_mul]

theorem jetChristoffel_flat_pair (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (g : JetTensor ι ℂ) {a b : ι} (hab : a ≠ b) (ha : g {a} = 0) (hb : g {b} = 0)
    (l i j : Index) :
    jetChristoffel (2 : ℂ)⁻¹ d g (inverseMetricJet g) l i j {a,b} =
      (2 : ℂ)⁻¹ * (wardSign l * (d {a,b} i * g {a,b} l j + d {a,b} j * g {a,b} l i -
        d {a,b} l * g {a,b} i j)) := by
  simp only [jetChristoffel, wardJetMul_pair _ _ hab, jetD, hd, zero_mul, ha, hb, Matrix.zero_apply,
    mul_zero, add_zero, sub_zero, inverseMetricJet_empty, metricEta_apply_sign,
    ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem contracted_jetChristoffel_flat_pair (d : Finset ι → Index → ℂ) (hd : ∀ i, d ∅ i = 0)
    (g : JetTensor ι ℂ) {a b : ι} (hab : a ≠ b) (ha : g {a} = 0) (hb : g {b} = 0)
    (hs : ∀ i j, g {a,b} i j = g {a,b} j i) (l : Index) :
    (∑ i, ∑ j, (metricEta : CTensor) i j *
      jetChristoffel (2 : ℂ)⁻¹ d g (inverseMetricJet g) l i j {a,b}) =
      wardSign l * deDonderSymbol (d {a,b}) (g {a,b}) l := by
  rw [contract_metricEta]
  unfold deDonderSymbol flatTrace flatDivergence
  simp only [jetChristoffel_flat_pair d hd g hab ha hb]
  calc
    _ = ∑ i, wardSign l *
        (wardSign i * d {a,b} i * g {a,b} i l -
          (2 : ℂ)⁻¹ * d {a,b} l * (wardSign i * g {a,b} i i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs l i]
      ring
    _ = _ := by simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]

theorem scalar_gradient_deDonder (p q : Index → ℂ)
    (hp : waveSquare p = 0) (hq : waveSquare q = 0) (l : Index) :
    deDonderSymbol (fun i => p i + q i) (pairScalarGradient p q 1 1) l = 0 := by
  have h := pairScalarGradient_divergence p q 1 1 l
  simp only [hp, hq, zero_mul, add_zero] at h
  rw [flatTraceReverse, flatDivergence_sub, flatDivergence_smul, flatDivergence_eta] at h
  unfold deDonderSymbol
  convert h using 1
  ring

end QG.Scalar.Scattering
