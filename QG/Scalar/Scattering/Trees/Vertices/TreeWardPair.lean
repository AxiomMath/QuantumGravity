import QG.Scalar.Scattering.Trees.Vertices.TreeWardMomentum
import QG.Scalar.Scattering.Trees.Vertices.TreeWardTopEuler

/-! The stationary pair correction in the canonical finite tree. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

theorem jetEulerAt_topDelta_symbol (c : Constants) (k : ι → Four)
    (A : Finset ι) (hA : A.Nonempty) (u' u : Finset ι → Mode) (hu₀ : u ∅ = 0)
    (du : Mode) (hu : TopDelta A u' u du) (hs : ∀ i j, du.1 i j = du.1 j i) :
    TopDelta A (jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) u')
      (jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) u) (linearEulerSymbol (derivativeMultiplier k A) du) := by
  have hv₀ : 0 < c.vertex :=
    Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity) c.quantum)
  have hv : (c.vertex : ℂ) ≠ 0 := by exact_mod_cast hv₀.ne'
  have h0 (i : Index) : derivativeMultiplier k ∅ i = 0 := by simp [derivativeMultiplier, minkowski]
  have h := jetEulerAt_topDelta hA (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2)
    (derivativeMultiplier k) h0 u' u hu₀ du hu hs
  have hc : (-((c.vertex : ℂ)) * (2 / (c.vertex : ℂ) ^ 2)) * (c.vertex : ℂ) = -2 := by field_simp [hv]
  simpa only [linearEulerSymbol, linearRicciSymbol_smul, flatTraceReverse_smul, flatRaise_smul,
    smul_smul, hc] using h

theorem jetDeDonder_symm (w : ℂ) (J : Mode) (hJ : ∀ i j, J.1 i j = J.1 j i) (i j : Index) :
    (jetDeDonder (2 : ℂ)⁻¹ w J).1 i j = (jetDeDonder (2 : ℂ)⁻¹ w J).1 j i := by
  have he : (((metricEta : CTensor) i j) = (metricEta : CTensor) j i) := by
    by_cases h : i = j
    · subst j; rfl
    · simp [metricEta_apply_sign, h, Ne.symm h]
  simp only [jetDeDonder_symbol, Prod.smul_fst, flatTraceReverse, flatRaise_apply,
    Matrix.smul_apply, Matrix.sub_apply, he, hJ i j, smul_eq_mul]
  ring

variable [Fintype ι]

/-- At a non-null pair, the actual first correction solves the full Euler
equation provided the original raised metric source is symmetric and conserved. -/
theorem jetPartialTree_pair_stationary (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) (hA : A.card = 2) (hn : squareMass k A ≠ 0) :
    let d := derivativeMultiplier k
    let α := 2 / (c.vertex : ℂ) ^ 2
    let w := fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)
    let E := jetEulerAt (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d
    let J := E (jetSeed u) A
    (∀ i j, J.1 i j = J.1 j i) →
    (∀ j, (∑ i, d A i * J.1 i j) = 0) →
    E (jetPartialTree (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d w u 1) A = 0 := by
  let d := derivativeMultiplier k
  let α := 2 / (c.vertex : ℂ) ^ 2
  let w := fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)
  let E := jetEulerAt (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d
  let J := E (jetSeed u) A
  let V := jetDeDonder (2 : ℂ)⁻¹ (w A) J
  let f := jetPartialTree (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d w u 1
  change (∀ i j, J.1 i j = J.1 j i) →
    (∀ j, (∑ i, d A i * J.1 i j) = 0) → E f A = 0
  intro hsym hcon
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA]; decide)
  have hf : TopDelta A f (jetSeed u) V := by
    constructor
    · intro B hB
      have hcard : B.card ≠ 2 := by have := Finset.card_lt_card hB; omega
      simp [f, jetPartialTree, hcard]
    · simp [f, jetPartialTree, hA, V, J, E]
  have he : TopDelta A (E f) (E (jetSeed u)) (linearEulerSymbol (d A) V) :=
    jetEulerAt_topDelta_symbol c k A hne f (jetSeed u) (by simp [jetSeed]) V hf
      (jetDeDonder_symm (w A) J hsym)
  have ht : E f A = J + linearEulerSymbol (d A) V := he.2
  rw [ht]
  change J + linearEulerSymbol (derivativeMultiplier k A)
    (jetDeDonder (2 : ℂ)⁻¹ ((squareMass k A)⁻¹ : ℝ) J) = 0
  rw [linearEulerSymbol_pairWeight k A J hn hcon, add_neg_cancel]

/-- Two stationary polynomial fields with equal lower slots can differ at a
non-null transfer only by a metric gauge vector in that slot. -/
theorem stationary_topDifference_isGauge (c : Constants) (k : ι → Four)
    (A : Finset ι) (hA : A.Nonempty) (hn : squareMass k A ≠ 0)
    (u' u : Finset ι → Mode) (hu₀ : u ∅ = 0) (hlo : AgreeBelow A u' u)
    (hSym : ∀ i j, (u' A - u A).1 i j = (u' A - u A).1 j i)
    (he : jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) u' A =
      jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
        (derivativeMultiplier k) u A) :
    ∃ b, u' A = u A + (flatGauge (momentumCovector (∑ i ∈ A, k i)) b, 0) := by
  let du := u' A - u A
  have h := jetEulerAt_topDelta_symbol c k A hA u' u hu₀ du hlo.delta hSym
  have hm := h.2
  rw [he] at hm
  have hz : linearEulerSymbol (derivativeMultiplier k A) du = 0 :=
    add_left_cancel (hm.symm.trans (add_zero _).symm)
  have hp : waveSquare (derivativeMultiplier k A) ≠ 0 := by
    rw [waveSquare_derivativeMultiplier, neg_ne_zero]
    exact_mod_cast hn
  obtain ⟨b, hb⟩ := linearEulerSymbol_kernel _ du hp hz
  have hg : flatGauge (derivativeMultiplier k A) b =
      flatGauge (momentumCovector (∑ i ∈ A, k i)) (fun i => Complex.I * b i) := by
    ext i j
    simp only [flatGauge, Matrix.of_apply, derivativeMultiplier_momentumCovector]
    ring
  rw [hg] at hb
  exact ⟨_, hlo.delta.2.trans (congrArg (u A + ·) hb)⟩

omit [Fintype ι] in
/-- The top field can be omitted when reading the density at zero total
momentum. This applies to the four-leg coefficient before any screen projection. -/
theorem jetLagrangianAt_top_zeroTransfer (c : Constants) (k : ι → Four)
    (A : Finset ι) (hA : A.Nonempty) (hK : ∑ i ∈ A, k i = 0)
    (u' u : Finset ι → Mode) (hlo : AgreeBelow A u' u)
    (hSym : ∀ i j, (u' A - u A).1 i j = (u' A - u A).1 j i) :
    jetLagrangianAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) u' A =
    jetLagrangianAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) u A := by
  have h0 (i : Index) : derivativeMultiplier k ∅ i = 0 := by simp [derivativeMultiplier, minkowski]
  have hA0 (i : Index) : derivativeMultiplier k A i = 0 := by simp [derivativeMultiplier, hK, minkowski]
  have h := jetLagrangianAt_topDelta hA (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2)
    (derivativeMultiplier k) h0 u' u (u' A - u A) hlo.delta hSym
  have he : linearRicciSymbol (derivativeMultiplier k A) ((c.vertex : ℂ) • (u' A - u A).1) = 0 := by
    ext i j
    simp [linearRicciSymbol, hA0, waveSquare]
  simpa only [he, flatTrace, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] using h.2

end QG.Scalar.Scattering
