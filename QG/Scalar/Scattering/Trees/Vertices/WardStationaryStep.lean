import QG.Scalar.Scattering.Trees.Vertices.WardSourceSymmetry

/-! An arbitrary-degree de Donder step preserves lower Euler slots and kills
its own source when the source is symmetric and conserved. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev wardEuler (c : Constants) (k : ι → Four) :=
  jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1 (derivativeMultiplier k)

abbrev wardPartial (c : Constants) (k : ι → Four) (u : ι → Mode) (n : ℕ) :=
  jetPartialTree (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
    (derivativeMultiplier k) (fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)) u n

omit [Fintype ι] in
theorem wardEuler_empty (c : Constants) (k : ι → Four) (U : Finset ι → Mode) :
    wardEuler c k U ∅ = 0 := by
  let g := jetMetric (c.vertex : ℂ) U
  let h := inverseMetricJet g
  let d := derivativeMultiplier k
  let Γ := jetChristoffel (2 : ℂ)⁻¹ d g h
  let φ := fun B => (U B).2
  have hd (i : Index) : d ∅ i = 0 := by simp [d, derivativeMultiplier, minkowski]
  have hΓ := jetChristoffel_flat_empty (2 : ℂ)⁻¹ d hd g h
  have hR := jetRicci_flat_empty d hd Γ hΓ
  have hT := jetGradProduct_flat_empty d hd φ
  have hb := jetBox_flat_empty d hd h Γ φ
  change jetEuler _ _ _ g h (fun B => 1 • jetRicci d Γ B) (fun B => 1 • jetGradProduct d φ B)
    _ (fun B => 1 * jetBox d h Γ φ B) ∅ = _
  simp [jetEuler, jetTraceAdjust, jetTrace, wardJetMatrixMul_empty, wardJetMatrixScale_empty,
    wardJetMul_empty, hR, hT, hb]

theorem wardPartial_momentum_zero (c : Constants) (k : ι → Four) (u : ι → Mode) (n : ℕ) :
    wardPartial c k u n ∅ = 0 := by
  induction n with
  | zero => simp [wardPartial, jetPartialTree, jetSeed]
  | succ n ih =>
    simpa [wardPartial, jetPartialTree] using ih

theorem wardPartial_atSingleton (c : Constants) (k : ι → Four) (u : ι → Mode) (n : ℕ) (a : ι) :
    wardPartial c k u n {a} = u a := by
  induction n with
  | zero => simp [wardPartial, jetPartialTree, jetSeed]
  | succ n ih =>
    simpa only [wardPartial, jetPartialTree, Finset.card_singleton,
      ite_eq_right (show 1 ≠ n + 2 by omega), add_zero] using ih

theorem wardPartial_symm (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i) (n : ℕ) :
    ∀ A i j, (wardPartial c k u n A).1 i j = (wardPartial c k u n A).1 j i := by
  induction n with
  | zero =>
    intro A i j
    simp only [wardPartial, jetPartialTree, jetSeed, Prod.fst_sum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [hs]
  | succ n ih =>
    intro A i j
    have hE := WardJet.jetEulerAt_metric_symm c k (wardPartial c k u n)
      (wardPartial_momentum_zero c k u n) ih A
    unfold wardPartial
    rw [jetPartialTree]
    by_cases ha : A.card = n + 2
    · simp only [ite_eq_left ha, Prod.fst_add, Matrix.add_apply, ih, jetDeDonder_symm _ _ hE i j]
    · simpa only [ite_eq_right ha, add_zero] using ih A i j

theorem wardPartial_step_stationary (c : Constants) (k : ι → Four) (u : ι → Mode)
    (n : ℕ) (A : Finset ι) (hA : A.card = n + 2) (hn : squareMass k A ≠ 0)
    (hS : ∀ i j, (wardEuler c k (wardPartial c k u n) A).1 i j =
      (wardEuler c k (wardPartial c k u n) A).1 j i)
    (hD : ∀ j, ∑ i, derivativeMultiplier k A i *
      (wardEuler c k (wardPartial c k u n) A).1 i j = 0) :
    wardEuler c k (wardPartial c k u (n + 1)) A = 0 := by
  let U := wardPartial c k u n
  let U' := wardPartial c k u (n + 1)
  let E := wardEuler c k
  let J := E U A
  let W := jetDeDonder (2 : ℂ)⁻¹ ((squareMass k A)⁻¹ : ℝ) J
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hΔ : TopDelta A U' U W := by
    constructor
    · intro B hB
      have hBc := Finset.card_lt_card hB
      have hne : B.card ≠ n + 2 := by omega
      simp only [U', U, wardPartial, jetPartialTree, ite_eq_right hne, add_zero]
    · simp only [U', U, wardPartial, jetPartialTree, ite_eq_left hA, W, J, E, wardEuler]
  have htop := (jetEulerAt_topDelta_symbol c k A hAne U' U (wardPartial_momentum_zero c k u n)
    W hΔ (jetDeDonder_symm _ _ hS)).2
  change E U' A = J + linearEulerSymbol (derivativeMultiplier k A) W at htop
  change E U' A = 0
  rw [htop]
  change J + linearEulerSymbol (derivativeMultiplier k A)
    (jetDeDonder (2 : ℂ)⁻¹ ((squareMass k A)⁻¹ : ℝ) J) = 0
  rw [linearEulerSymbol_pairWeight k A J hn hD, add_neg_cancel]

theorem wardPartial_step_preserve (c : Constants) (k : ι → Four) (u : ι → Mode)
    (n : ℕ) (A : Finset ι) (hA : A.card < n + 2) :
    wardEuler c k (wardPartial c k u (n + 1)) A = wardEuler c k (wardPartial c k u n) A := by
  obtain rfl | hAne := A.eq_empty_or_nonempty
  · rw [wardEuler_empty, wardEuler_empty]
  let U := wardPartial c k u n
  let U' := wardPartial c k u (n + 1)
  have hΔ : TopDelta A U' U 0 := by
    constructor
    · intro B hB
      have hBc := Finset.card_lt_card hB
      have hne : B.card ≠ n + 2 := by omega
      simp only [U', U, wardPartial, jetPartialTree, ite_eq_right hne, add_zero]
    · simp only [U', U, wardPartial, jetPartialTree, ite_eq_right hA.ne]
  have htop := (jetEulerAt_topDelta_symbol c k A hAne U' U (wardPartial_momentum_zero c k u n)
    0 hΔ (fun i j => by simp)).2
  have hzero : linearEulerSymbol (derivativeMultiplier k A) 0 = 0 := by
    simp [linearEulerSymbol, linearRicciSymbol, flatDivergence, flatTrace, flatTraceReverse, flatRaise,
      show (Matrix.of (fun _ _ : Index => (0 : ℂ)) : CTensor) = 0 from Matrix.ext fun _ _ => rfl]
  rw [hzero, add_zero] at htop
  exact htop

end QG.Scalar.Scattering
