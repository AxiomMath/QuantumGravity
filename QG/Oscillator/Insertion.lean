import QG.Oscillator.EntryBounds
import QG.Oscillator.Number
import QG.Spectral.Commutator

noncomputable section

open scoped InnerProductSpace

namespace QG.Oscillator

open ScalarModel Spectral Recognition

variable {H : Hilbert} {n w : ℕ} {a p C ε hbar : ℝ}

private theorem difference_graph {A B : PartialOp H} {x u v : H.E}
    (hu : Graph A x u) (hv : Graph B x v) : Graph (A - B) x (u - v) := by
  obtain ⟨hA, rfl⟩ := hu
  obtain ⟨hB, rfl⟩ := hv
  exact ⟨⟨hA, hB⟩, rfl⟩

private theorem difference_symmetric {A B : PartialOp H}
    (hA : A.IsFormalAdjoint A) (hB : B.IsFormalAdjoint B) :
    (A - B).IsFormalAdjoint (A - B) := by
  intro x y
  rw [LinearPMap.sub_apply, LinearPMap.sub_apply, inner_sub_left, inner_sub_right]
  exact congrArg₂ (· - ·) (hA ⟨x, x.property.1⟩ ⟨y, y.property.1⟩)
    (hB ⟨x, x.property.2⟩ ⟨y, y.property.2⟩)

/-- Bound the difference on the intersection of the two spectral graphs. -/
theorem insertion_bound (b : HilbertBasis (Occupation n) ℂ H.E) (ha : 0 ≤ a)
    (d : Occupation n → ℝ) (hd : ∀ j, 1 ≤ d j) (_hp : 0 ≤ p) (hC : 0 ≤ C)
    (hp : ∀ j, d j ^ p ≤ C * growth a j) (hε : 0 ≤ ε)
    {T B : Entries n} (hs : ∀ i j, T i j - B i j ≠ 0 → Shift w i j)
    (he : ∀ i j, ‖T i j - B i j‖ ≤ ε * growth a j)
    {E F : Spectrum H} (hE : MatrixColumns E.operator b T) (hF : MatrixColumns F.operator b B)
    {x y u v : H.E} (hy : Graph ((weightSpectrum b (growth (a + a))).power 1) x y)
    (hu : Graph E.operator x u) (hv : Graph F.operator x v) :
    (weightSpectrum b d).graphBound p (u - v)
      (((((2 * w + 1) ^ n : ℕ) : ℝ) * (C * Real.exp (a * Real.sqrt w))) * ε * ‖y‖) := by
  classical
  let N : ℕ := (2 * w + 1) ^ n
  let K : ℝ := (C * Real.exp (a * Real.sqrt w)) * ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let D : Entries n := fun i j => T i j - B i j
  have hD : SparseMatrix D N := sparse_of_shift hs
  have hcol : MatrixColumns (E.operator - F.operator) b D := by
    intro j
    obtain ⟨s, hg, hT⟩ := hE j
    obtain ⟨t, hk, hB⟩ := hF j
    exact ⟨s - t, difference_graph hg hk, fun i => by
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hT, hB]⟩
  have hsym : (E.operator - F.operator).IsFormalAdjoint (E.operator - F.operator) :=
    difference_symmetric (realSymmetric E measurable_id) (realSymmetric F measurable_id)
  have hentry (i j : Occupation n) (hij : D i j ≠ 0) :
      |d i ^ p| * ‖D i j‖ ≤ K * |growth (a + a) j| := by
    have hdi : 0 ≤ d i ^ p := Real.rpow_nonneg (zero_le_one.trans (hd i)) _
    have hgj := (growth_pos a j).le
    have hw := (hp i).trans (mul_le_mul_of_nonneg_left ((hs i j hij).growth_le ha) hC)
    rw [abs_of_nonneg hdi, abs_of_pos (growth_pos _ _)]
    calc
      _ ≤ (C * (Real.exp (a * Real.sqrt w) * growth a j)) * (ε * growth a j) :=
        mul_le_mul hw (he i j) (norm_nonneg _) (by positivity)
      _ = _ := by rw [growth_add]; dsimp [K]; ring
  have hb : (weightSpectrum b d).graphBound p (u - v) ((N : ℝ) * K * ‖y‖) := by
    apply (weightBoundIff b d p (u - v) (by positivity)).mpr
    intro t
    choose supp hsupp using hD.finiteCol
    let s := t.biUnion supp
    have hrow (i : Occupation n) (hi : i ∈ t) (j : Occupation n) (hij : D j i ≠ 0) : j ∈ s :=
      Finset.mem_biUnion.mpr ⟨i, hi, hsupp i j hij⟩
    have heq (i : Occupation n) (hi : i ∈ t) :
        b.repr (u - v) i = ∑ j ∈ s, D i j * b.repr x j :=
      hcol.row hsym (difference_graph hu hv) i (hrow i hi)
    have hm := weightMoment b (growth (a + a)) hy
    have hfinite : ∑ j ∈ s, ‖(growth (a + a) j : ℂ) * b.repr x j‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      simpa only [Real.rpow_one] using
        (hm.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hm.tsum_eq
    calc
      _ = ∑ i ∈ t, ‖(↑(d i ^ p) : ℂ) * ∑ j ∈ s, D i j * b.repr x j‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [heq i hi]
      _ ≤ ((N : ℝ) * K) ^ 2 * ∑ j ∈ s, ‖(growth (a + a) j : ℂ) * b.repr x j‖ ^ 2 :=
        finiteSparseUpper D N hD.col hD.row (fun i => d i ^ p) (growth (a + a)) K hentry s t (b.repr x)
      _ ≤ ((N : ℝ) * K) ^ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hfinite (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  simpa only [N, K, mul_assoc] using hb

/-- Damping by the exponential of the square root of the number operator. -/
def regularizer (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (a : ℝ) : Op H :=
  (number hh U).bounded (fun e => (↑(Real.exp (-(a * Real.sqrt e))) : ℂ))

/-- The regularizer sends every vector into the first exponential weight graph. -/
theorem regularizer_growth_bound (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (ha : 0 ≤ a) (x : H.E) :
    (weightSpectrum (occupationBasis hh U) (growth a)).graphBound 1
      (regularizer hh U a x) (Real.exp a * ‖x‖) := by
  let b := occupationBasis hh U
  let f : ℝ → ℂ := fun e => (↑(Real.exp (-(a * Real.sqrt e))) : ℂ)
  have hf : IsBoundedBorel f := by
    refine ⟨by dsimp [f]; fun_prop, 1, fun e => ?_⟩
    change ‖(Real.exp (-(a * Real.sqrt e)) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg ha (Real.sqrt_nonneg _))
  have hcoord (j : Occupation n) :
      b.repr (regularizer hh U a x) j = (damp a (level j) : ℂ) * b.repr x j := by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact (basisDiagonal b (fun i => (level i : ℝ))).boundedCoeff hf x j
  have hpoint (j : Occupation n) : growth a j * damp a (level j) ≤ Real.exp a := by
    have h := sqrt_add_bound (x := 1) (y := (level j : ℝ)) zero_le_one (Nat.cast_nonneg _)
    rw [Real.sqrt_one] at h
    have hscaled := mul_le_mul_of_nonneg_left h ha
    unfold growth shiftLevel damp
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hscaled]
  apply (weightBoundIff b (growth a) 1 (regularizer hh U a x) (by positivity)).mpr
  intro t
  have hm := repr_sq_sum b x
  calc
    _ ≤ ∑ j ∈ t, (Real.exp a) ^ 2 * ‖b.repr x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj := mul_nonneg (growth_pos a j).le (damp_pos a (level j)).le
      rw [Real.rpow_one, hcoord, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hj, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj (hpoint j) 2) (sq_nonneg _)
    _ = (Real.exp a) ^ 2 * ∑ j ∈ t, ‖b.repr x j‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (Real.exp a) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
      ((hm.summable.sum_le_tsum t fun _ _ => sq_nonneg _).trans_eq hm.tsum_eq) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

end QG.Oscillator
