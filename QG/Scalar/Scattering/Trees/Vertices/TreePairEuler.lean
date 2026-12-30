import QG.Scalar.Scattering.Trees.Vertices.TreePairJet

/-! Euler tensor at the first nonzero curvature and scalar stress coefficient. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

theorem wardPair_multiplier_add (k : ι → Four) {a b : ι} (hab : a ≠ b) (i : Index) :
    derivativeMultiplier k {a, b} i = derivativeMultiplier k {a} i + derivativeMultiplier k {b} i := by
  have hm (p q X : Four) : minkowski (p + q) X = minkowski p X + minkowski q X := by
    simp only [minkowski, Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  simp [derivativeMultiplier, Finset.sum_pair hab, hm, mul_add]

private theorem wardPair_traceAdjust (g h R : JetTensor ι ℂ)
    (hg : g ∅ = metricEta) (hh : h ∅ = metricEta) {a b : ι} (hab : a ≠ b)
    (h₀ : R ∅ = 0) (ha : R {a} = 0) (hb : R {b} = 0) :
    jetTraceAdjust (2 : ℂ)⁻¹ g h R ∅ = 0 ∧
    jetTraceAdjust (2 : ℂ)⁻¹ g h R {a} = 0 ∧
    jetTraceAdjust (2 : ℂ)⁻¹ g h R {b} = 0 ∧
    jetTraceAdjust (2 : ℂ)⁻¹ g h R {a, b} = flatTraceReverse (R {a, b}) := by
  have ht₀ : jetTrace h R ∅ = 0 := by simp [jetTrace, wardJetMul_empty, h₀]
  have hta : jetTrace h R {a} = 0 := by simp [jetTrace, wardJetMul_singleton, h₀, ha]
  have htb : jetTrace h R {b} = 0 := by simp [jetTrace, wardJetMul_singleton, h₀, hb]
  have htab : jetTrace h R {a, b} = flatTrace (R {a, b}) := by
    simp only [jetTrace, wardJetMul_pair _ _ hab, hh, h₀, ha, hb, Matrix.zero_apply, mul_zero, add_zero]
    exact contract_metricEta _
  simp [jetTraceAdjust, wardJetMatrixScale_empty, wardJetMatrixScale_singleton,
    wardJetMatrixScale_pair _ _ hab, h₀, ha, hb, ht₀, hta, htb, htab, hg, flatTraceReverse]

theorem jetEuler_ward_pair (vertex α : ℂ) (g h R T : JetTensor ι ℂ)
    (hg : g ∅ = metricEta) (hh : h ∅ = metricEta) {a b : ι} (hab : a ≠ b)
    (hR₀ : R ∅ = 0) (hRa : R {a} = 0) (hRb : R {b} = 0)
    (hT₀ : T ∅ = 0) (hTa : T {a} = 0) (hTb : T {b} = 0)
    (volume box : Finset ι → ℂ) (hv : volume ∅ = 1) :
    (jetEuler vertex α (2 : ℂ)⁻¹ g h R T volume box {a, b}).1 =
      vertex • flatRaise (-α • flatTraceReverse (R {a, b}) + (2 : ℂ)⁻¹ • flatTraceReverse (T {a, b})) := by
  obtain ⟨hR₀', hRa', hRb', hRab⟩ := wardPair_traceAdjust g h R hg hh hab hR₀ hRa hRb
  obtain ⟨hT₀', hTa', hTb', hTab⟩ := wardPair_traceAdjust g h T hg hh hab hT₀ hTa hTb
  simp [jetEuler, wardJetMatrixScale_pair _ _ hab, wardJetMatrixMul_pair _ _ hab,
    wardJetMatrixMul_singleton, wardJetMatrixMul_empty,
    hR₀', hRa', hRb', hRab, hT₀', hTa', hTb', hTab, hv, hh, flatRaise]

theorem linearEulerSymbol_zero_ricci (p : Index → ℂ) (U : Mode)
    (h : linearEulerSymbol p U = 0) : linearRicciSymbol p U.1 = 0 := by
  have h₁ : (-2 : ℂ) • flatRaise (flatTraceReverse (linearRicciSymbol p U.1)) = 0 :=
    congrArg Prod.fst h
  have h₂ := (smul_eq_zero.mp h₁).resolve_left (by norm_num)
  have h₃ := congrArg (fun T : CTensor => flatTraceReverse (flatRaise T)) h₂
  simpa [flatRaise_involution, flatTraceReverse_involution,
    show flatTraceReverse (flatRaise (0 : CTensor)) = 0 by simp [flatTraceReverse, flatRaise, flatTrace]] using h₃

theorem wardPair_raised_divergence (p : Index → ℂ) (vertex α : ℂ) (R T : CTensor)
    (hR : ∀ j, flatDivergence p (flatTraceReverse R) j = 0)
    (hT : ∀ j, flatDivergence p (flatTraceReverse T) j = 0) (j : Index) :
    (∑ i, p i * (vertex • flatRaise (-α • flatTraceReverse R + (2 : ℂ)⁻¹ • flatTraceReverse T) : CTensor) i j) = 0 := by
  let Q := -α • flatTraceReverse R + (2 : ℂ)⁻¹ • flatTraceReverse T
  have hd (F G : CTensor) : flatDivergence p (F + G) j =
      flatDivergence p F j + flatDivergence p G j := by
    simp only [flatDivergence, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hQ : flatDivergence p Q j = 0 := by
    simp only [Q, hd, flatDivergence_smul, hR, hT, mul_zero, add_zero]
  have h := flatRaisedDivergence p (flatRaise Q) j
  rw [flatRaise_involution, hQ] at h
  have hs : wardSign j ≠ 0 := by by_cases hj : j = 0 <;> simp [wardSign, hj]
  have h' := (mul_eq_zero.mp h.symm).resolve_left hs
  change (∑ i, p i * (vertex • flatRaise Q : CTensor) i j) = 0
  rw [show (∑ i, p i * (vertex • flatRaise Q : CTensor) i j) =
    vertex * ∑ i, p i * flatRaise Q i j by simp [Matrix.smul_apply, Finset.mul_sum, mul_left_comm]]
  rw [h', mul_zero]

theorem wardPair_raised_symm (vertex α : ℂ) (R T : CTensor)
    (hR : ∀ i j, R i j = R j i) (hT : ∀ i j, T i j = T j i) (i j : Index) :
    (vertex • flatRaise (-α • flatTraceReverse R + (2 : ℂ)⁻¹ • flatTraceReverse T) : CTensor) i j =
    (vertex • flatRaise (-α • flatTraceReverse R + (2 : ℂ)⁻¹ • flatTraceReverse T) : CTensor) j i := by
  have he : (metricEta : CTensor) i j = (metricEta : CTensor) j i := by
    by_cases hij : i = j
    · subst j; rfl
    · simp [metricEta_apply_sign, hij, Ne.symm hij]
  simp only [flatRaise_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    flatTraceReverse, Matrix.sub_apply, he, hR i j, hT i j]
  ring

end QG.Scalar.Scattering
