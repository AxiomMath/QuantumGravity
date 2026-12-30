import QG.Scalar.BlackHoles.Records.Memory.Subadditive
import QG.Spectral.Diagonal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Volume V. The exterior exponential has a bounded rejection norm on the eight- and
nine-leg hard band. The bound uses compression of the square of the exponential and does
not require the sharp band to reduce it. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexOrder ENNReal Topology
open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

namespace QG.Scalar.Binding.PressureHardExterior

variable {H K L : Hilbert}

private theorem exp_chord {t x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Real.exp (-t * x) ≤ Real.exp (-t) + (1 - Real.exp (-t)) * (1 - x) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (sub_nonneg.mpr hx₁) hx₀ (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm x (-t)] at h
  calc
    _ ≤ (1 - x) + x * Real.exp (-t) := h
    _ = _ := by ring

/-- The scalar chord inequality lifted to a positive one-particle contraction. -/
theorem one_particle_exp_chord (B : Op H) (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1) (t : ℝ) :
    NormedSpace.exp ((-t) • B) ≤ (Real.exp (-t)) • (1 : Op H) +
      (1 - Real.exp (-t)) • (1 - B) := by
  nontriviality (Op H)
  have hsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB₀
  have hnorm := (CStarAlgebra.norm_le_one_iff_of_nonneg B hB₀).mpr hB₁
  have hle : cfc (fun x : ℝ => Real.exp (-t * x)) B ≤
      cfc (fun x : ℝ => Real.exp (-t) + (1 - Real.exp (-t)) * (1 - x)) B := by
    refine cfc_mono ?_ (by fun_prop) (by fun_prop)
    intro x hx
    exact exp_chord (spectrum_nonneg_of_nonneg hB₀ hx)
      ((Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hnorm))
  have hsa' : IsSelfAdjoint ((-t) • B) := (IsSelfAdjoint.all (-t)).smul hsa
  rw [cfc_comp_const_mul (-t) Real.exp B (by fun_prop) hsa,
    CFC.real_exp_eq_normedSpace_exp hsa', cfc_const_add .., cfc_const_mul ..,
    cfc_sub .., cfc_id' .., cfc_const (1 : ℝ) B hsa, map_one,
    Algebra.algebraMap_eq_smul_one] at hle
  exact hle

/-- The sharp-band compression controls the square exponential even when the
band projection and the exterior exponent fail to commute. -/
theorem compressed_one_particle_exp (J B : Op H) (hJ : IsStarProjection J)
    (hB₀ : 0 ≤ B) (hB₁ : B ≤ 1) {C : Op H} (hC : J * (1 - B) * J = C) (l : ℝ) :
    J * NormedSpace.exp ((-2 * l) • B) * J ≤
      Real.exp (-2 * l) • J + (1 - Real.exp (-2 * l)) • C := by
  have h := hJ.isSelfAdjoint.conjugate_le_conjugate
    (one_particle_exp_chord B hB₀ hB₁ (2 * l))
  simpa only [neg_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    hJ.isIdempotentElem.eq, hC] using h

/-- The operator X is the transported exterior mask and β is its momentum
envelope. The complement in the sharp band is the transported interior mask. -/
theorem compressed_mask_exp (J β X : Op H) (hJ : IsStarProjection J)
    (hβ : IsSelfAdjoint β) (hβ₁ : β * β ≤ 1) (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1)
    (hJβ : J * β = J) (l : ℝ) :
    J * NormedSpace.exp ((-2 * l) • (β * X * β)) * J ≤
      Real.exp (-2 * l) • J + (1 - Real.exp (-2 * l)) • (J * (1 - X) * J) := by
  have hβJ : β * J = J := by
    simpa only [star_mul, hβ.star_eq, hJ.isSelfAdjoint.star_eq] using congrArg star hJβ
  have h₀ := hβ.conjugate_nonneg hX₀
  have h₁ := (hβ.conjugate_le_conjugate hX₁).trans (by simpa only [mul_one] using hβ₁)
  apply compressed_one_particle_exp J (β * X * β) hJ h₀ h₁ _ l
  have he : J * (β * X * β) * J = J * X * J := by
    calc
      _ = (J * β) * X * (β * J) := by noncomm_ring
      _ = _ := by rw [hJβ, hβJ, mul_assoc]
  rw [mul_sub, sub_mul, he, mul_sub, sub_mul]

/-- The two spectral blocks of the compressed interior operator imply its
affine domination by the retained threshold projection. -/
theorem threshold_majorant (C P : Op H) (hC : C ≤ 1)
    (hP : IsStarProjection P) (hCP : Commute C P) (θ : ℝ)
    (hLow : (1 - P) * C * (1 - P) ≤ θ • (1 - P)) :
    C ≤ θ • (1 : Op H) + (1 - θ) • P := by
  have hHigh := hP.isSelfAdjoint.conjugate_le_conjugate hC
  have hDecompose : C = P * C * P + (1 - P) * C * (1 - P) := by
    have hp : P * C * P = C * P := by
      rw [hCP.eq.symm, mul_assoc, hP.isIdempotentElem.eq]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hp, hCP.eq]
    abel
  calc
    _ = P * C * P + (1 - P) * C * (1 - P) := hDecompose
    _ ≤ P + θ • (1 - P) := add_le_add (by simpa only [mul_one, hP.isIdempotentElem.eq] using hHigh) hLow
    _ = _ := by simp only [smul_sub, sub_smul, one_smul]; abel

/-- Compress the positive squared effect on the rejected subspace. The estimate
allows the effect to send vectors across the sharp band. -/
theorem rejection_of_compressed_square (J P E : Op H) (hJ : IsStarProjection J)
    (hP : IsStarProjection P) (hJP : J * P = P) {a : ℝ} (ha : 0 ≤ a)
    (hBound : J * (E * star E) * J ≤ a • J + (1 - a) • P) :
    ‖(J - P) * E‖ ≤ Real.sqrt a := by
  have hPJ : P * J = P := by
    simpa only [star_mul, hJ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq] using congrArg star hJP
  let Q := J - P
  have hQJ : Q * J = Q := by simp only [Q, sub_mul, hPJ, hJ.isIdempotentElem.eq]
  have hJQ : J * Q = Q := by simp only [Q, mul_sub, hJP, hJ.isIdempotentElem.eq]
  have hQP : Q * P = 0 := by simp only [Q, sub_mul, hJP, hP.isIdempotentElem.eq, sub_self]
  have hQQ : Q * Q = Q := by rw [show Q * Q = Q * J - Q * P by rw [← mul_sub], hQJ, hQP, sub_zero]
  have hQsa : IsSelfAdjoint Q := hJ.isSelfAdjoint.sub hP.isSelfAdjoint
  have hQproj : IsStarProjection Q := ⟨hQQ, hQsa⟩
  have hSq : (Q * E) * star (Q * E) ≤ a • Q := by
    calc
      _ = Q * (J * (E * star E) * J) * Q := by
        rw [star_mul, hQsa.star_eq]
        calc
          _ = (Q * J) * (E * star E) * (J * Q) := by rw [hQJ, hJQ]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      _ ≤ Q * (a • J + (1 - a) • P) * Q := hQsa.conjugate_le_conjugate hBound
      _ = _ := by
        simp only [mul_add, mul_smul_comm, smul_mul_assoc, hQJ, hQP, hQQ,
          smul_zero, add_zero]
  have hSq' : (Q * E) * star (Q * E) ≤ a • (1 : Op H) :=
    hSq.trans (smul_le_smul_of_nonneg_left hQproj.le_one ha)
  have hNorm := (CStarAlgebra.norm_le_iff_le_algebraMap _ ha (mul_star_self_nonneg (Q * E))).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one] using hSq')
  rw [CStarRing.norm_self_mul_star] at hNorm
  exact Real.le_sqrt_of_sq_le (by simpa only [pow_two] using hNorm)

private theorem pull_left_mul (S : Split H K L) (A B : Op H) :
    S.left.pull (A * B) = S.left.pull A * S.left.pull B := by
  apply onTotal (pairTotal S)
  rintro ⟨x, y⟩
  simp only [S.first, mul_apply_eq_comp]

private theorem pull_left_exp (S : Split H K L) (A : Op H) :
    S.left.pull (NormedSpace.exp A) = NormedSpace.exp (S.left.pull A) := by
  let M : Op H →+* Op L := {
    toFun := S.left.pull
    map_one' := S.left.total
    map_zero' := map_zero S.left.pull
    map_mul' := pull_left_mul S
    map_add' := map_add S.left.pull }
  let +nondep : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Op L) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp M S.left.pull.continuous A

private theorem pull_left_nonneg (S : Split H K L) {A : Op H} (hA : 0 ≤ A) :
    0 ≤ S.left.pull A := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [pull_left_mul, ContinuousLinearMap.star_eq_adjoint, pullAdjoint,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact star_mul_self_nonneg _

private theorem pull_left_mono (S : Split H K L) {A B : Op H} (h : A ≤ B) :
    S.left.pull A ≤ S.left.pull B := by
  have h' := pull_left_nonneg S (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at h'

/-- Product operator on two actual Hilbert factors of a supplied split. -/
def tensorOperator (S : Split H K L) (A : Op H) (B : Op K) : Op L :=
  S.left.pull A * S.right.pull B

@[simp] theorem tensorOperator_pair (S : Split H K L) (A : Op H) (B : Op K)
    (x : H.E) (y : K.E) :
    tensorOperator S A B (S.pair x y) = S.pair (A x) (B y) := by
  rw [tensorOperator, mul_apply_eq_comp, S.second, S.first]

theorem tensorOperator_nonneg (S : Split H K L) {A : Op H} {B : Op K}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ tensorOperator S A B :=
  (split_commute S A B).mul_nonneg (pull_left_nonneg S hA) (pull_left_nonneg (swapLegs S) hB)

theorem tensorOperator_mono (S : Split H K L) {A A' : Op H} {B B' : Op K}
    (hA : 0 ≤ A') (hB : 0 ≤ B) (hAA' : A ≤ A') (hBB' : B ≤ B') :
    tensorOperator S A B ≤ tensorOperator S A' B' := by
  have ha := tensorOperator_nonneg S (sub_nonneg.mpr hAA') hB
  have hb := tensorOperator_nonneg S hA (sub_nonneg.mpr hBB')
  simp only [tensorOperator, map_sub, sub_mul, mul_sub, sub_nonneg] at ha hb ⊢
  exact ha.trans hb

theorem tensorOperator_project (S : Split H K L) {A : Op H} {B : Op K}
    (hA : IsStarProjection A) (hB : IsStarProjection B) :
    IsStarProjection (tensorOperator S A B) := by
  constructor
  · change tensorOperator S A B * tensorOperator S A B = tensorOperator S A B
    apply onTotal (pairTotal S)
    rintro ⟨x, y⟩
    simp only [mul_apply_eq_comp, tensorOperator_pair,
      ← mul_apply_eq_comp A A, ← mul_apply_eq_comp B B,
      hA.isIdempotentElem.eq, hB.isIdempotentElem.eq]
  · change star (tensorOperator S A B) = tensorOperator S A B
    simp only [tensorOperator, star_mul, ContinuousLinearMap.star_eq_adjoint,
      ← pullAdjoint, hA.isSelfAdjoint.adjoint_eq, hB.isSelfAdjoint.adjoint_eq]
    exact (split_commute S A B).eq.symm

/-- The range of a product of finite-rank factors is contained in the span
of the tensor products of bases of the two ranges. -/
theorem tensorOperator_finite_range (S : Split H K L) (A : Op H) (B : Op K)
    [FiniteDimensional ℂ A.toLinearMap.range] [FiniteDimensional ℂ B.toLinearMap.range] :
    FiniteDimensional ℂ (tensorOperator S A B).toLinearMap.range ∧
      Module.finrank ℂ (tensorOperator S A B).toLinearMap.range ≤
        Module.finrank ℂ A.toLinearMap.range * Module.finrank ℂ B.toLinearMap.range := by
  let a := stdOrthonormalBasis ℂ A.toLinearMap.range
  let b := stdOrthonormalBasis ℂ B.toLinearMap.range
  let p (ij : Fin (Module.finrank ℂ A.toLinearMap.range) ×
      Fin (Module.finrank ℂ B.toLinearMap.range)) :=
    S.pair (a ij.1 : H.E) (b ij.2 : K.E)
  let M := Submodule.span ℂ (Set.range p)
  let : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range p)
  have hPairs (x : A.toLinearMap.range) (y : B.toLinearMap.range) :
      S.pair (x : H.E) (y : K.E) ∈ M := by
    have hx : (x : H.E) = ∑ i, ⟪a i, x⟫_ℂ • (a i : H.E) := by
      have h := congrArg A.toLinearMap.range.subtype (a.sum_repr' x).symm
      simp only [map_sum, map_smul] at h
      exact h
    have hy : (y : K.E) = ∑ j, ⟪b j, y⟫_ℂ • (b j : K.E) := by
      have h := congrArg B.toLinearMap.range.subtype (b.sum_repr' y).symm
      simp only [map_sum, map_smul] at h
      exact h
    change pairWith S (y : K.E) (x : H.E) ∈ M
    rw [hx, map_sum]
    refine M.sum_mem fun i _ => ?_
    rw [map_smul]
    apply M.smul_mem
    change pairWith (swapLegs S) (a i : H.E) (y : K.E) ∈ M
    rw [hy, map_sum]
    refine M.sum_mem fun j _ => ?_
    rw [map_smul]
    exact M.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hRange : (tensorOperator S A B).toLinearMap.range ≤ M := by
    rintro _ ⟨x, rfl⟩
    let C := M.comap (tensorOperator S A B).toLinearMap
    change x ∈ C
    have hC : IsClosed (C : Set L.E) :=
      (Submodule.closed_of_finiteDimensional M).preimage (tensorOperator S A B).continuous
    apply hC.closure_subset_iff.mpr _ (S.full x)
    apply Submodule.span_le.mpr
    rintro _ ⟨v, w, rfl⟩
    change tensorOperator S A B (S.pair v w) ∈ M
    rw [tensorOperator_pair]
    exact hPairs ⟨A v, ⟨v, rfl⟩⟩ ⟨B w, ⟨w, rfl⟩⟩
  refine ⟨Submodule.finiteDimensional_of_le hRange, (Submodule.finrank_mono hRange).trans ?_⟩
  change Set.finrank ℂ (Set.range p) ≤ _
  simpa only [Fintype.card_prod, Fintype.card_fin] using finrank_range_le_card (R := ℂ) p

/-- Compression to product subspaces is exactly the product of the one-leg
compressions. The product isometry is specified by its action on paired vectors. -/
theorem tensorOperator_compress {H₀ K₀ L₀ : Hilbert} (S : Split H K L)
    (S₀ : Split H₀ K₀ L₀) (U : Iso H₀ H) (V : Iso K₀ K) (W : Iso L₀ L)
    (hPair : ∀ x y, W (S₀.pair x y) = S.pair (U x) (V y)) (A : Op H) (B : Op K) :
    sandwich W.toContinuousLinearMap (tensorOperator S A B) =
      tensorOperator S₀ (sandwich U.toContinuousLinearMap A) (sandwich V.toContinuousLinearMap B) := by
  apply onTotal (pairTotal S₀)
  rintro ⟨x, y⟩
  apply eqByTotal (pairTotal S₀)
  rintro ⟨u, v⟩
  rw [sandwichEntry]
  simp only [LinearIsometry.coe_toContinuousLinearMap, hPair, tensorOperator_pair,
    S.inner, S₀.inner, sandwichEntry]

private def affineProjection (a : ℝ) (P : Op H) : Op H :=
  a • (1 : Op H) + (1 - a) • P

private theorem affineProjection_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {P : Op H} (hP : 0 ≤ P) : 0 ≤ affineProjection a P :=
  add_nonneg (smul_nonneg ha.1 zero_le_one) (smul_nonneg (sub_nonneg.mpr ha.2) hP)

private theorem affineProjection_tensor_le (S : Split H K L) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) {A : Op H} {B : Op K}
    (hA : IsStarProjection A) (hB : IsStarProjection B) :
    tensorOperator S (affineProjection a A) (affineProjection a B) ≤
      affineProjection a (tensorOperator S A B) := by
  let X := S.left.pull A
  let Y := S.right.pull B
  have hXY : Commute (1 - X) (1 - Y) := by
    show (1 - X) * (1 - Y) = (1 - Y) * (1 - X)
    have h : X * Y = Y * X := (split_commute S A B).eq
    simp only [sub_mul, mul_sub, one_mul, mul_one, h]
    abel
  have hX : 0 ≤ 1 - X := sub_nonneg.mpr ((pull_left_mono S hA.le_one).trans_eq S.left.total)
  have hY : 0 ≤ 1 - Y := sub_nonneg.mpr
    ((pull_left_mono (swapLegs S) hB.le_one).trans_eq S.right.total)
  have hpos : 0 ≤ (a * (1 - a)) • ((1 - X) * (1 - Y)) :=
    smul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (hXY.mul_nonneg hX hY)
  have hEq : affineProjection a (X * Y) -
      affineProjection a X * affineProjection a Y = (a * (1 - a)) • ((1 - X) * (1 - Y)) := by
    simp only [affineProjection, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, sub_mul, mul_sub]
    module
  simp only [tensorOperator, affineProjection, map_add,
    ContinuousLinearMap.map_smul_of_tower, S.left.total, S.right.total]
  change affineProjection a X * affineProjection a Y ≤ affineProjection a (X * Y)
  exact sub_nonneg.mp (hEq.symm ▸ hpos)

/-- Successive ordered tensor splits of the hard band. The physical symmetric
sectors act by restriction of the ordered tensor operators. -/
structure TensorModel (H : Hilbert) where
  carrier : ℕ → Hilbert
  vacuum : Unitary (Register Unit) (carrier 0)
  split : ∀ n, Split H (carrier n) (carrier (n + 1))

variable (T : TensorModel H)

/-- Simultaneous tensor power, with the identity on the count-zero sector. -/
def tensorPower (A : Op H) : (n : ℕ) → Op (T.carrier n)
  | 0 => 1
  | n + 1 => tensorOperator (T.split n) A (tensorPower A n)

/-- The fixed-count generator acts by the sum of the one-particle operators on
each ordered leg. -/
def tensorGenerator (A : Op H) : (n : ℕ) → Op (T.carrier n)
  | 0 => 0
  | n + 1 => (T.split n).left.pull A + (T.split n).right.pull (tensorGenerator A n)

/-- The exponential of the leg sum is the simultaneous tensor power, on the
actual carrier of the successive splits. -/
theorem tensorPower_exp_eq (A : Op H) (n : ℕ) :
    tensorPower T (NormedSpace.exp A) n = NormedSpace.exp (tensorGenerator T A n) := by
  induction n with
  | zero => exact (NormedSpace.exp_zero).symm
  | succ n ih =>
    let +nondep : NormedAlgebra ℚ (Op (T.carrier (n + 1))) := .restrictScalars ℚ ℂ _
    change tensorOperator (T.split n) (NormedSpace.exp A) (tensorPower T (NormedSpace.exp A) n) =
      NormedSpace.exp ((T.split n).left.pull A + (T.split n).right.pull (tensorGenerator T A n))
    rw [NormedSpace.exp_add_of_commute (split_commute (T.split n) A (tensorGenerator T A n)),
      tensorOperator, ih, pull_left_exp (T.split n) A]
    exact congrArg (fun D => NormedSpace.exp ((T.split n).left.pull A) * D)
      (pull_left_exp (swapLegs (T.split n)) (tensorGenerator T A n))

theorem tensorGenerator_real_smul (r : ℝ) (A : Op H) (n : ℕ) :
    tensorGenerator T (r • A) n = r • tensorGenerator T A n := by
  induction n with
  | zero => exact (smul_zero r).symm
  | succ n ih =>
    change (T.split n).left.pull (r • A) + (T.split n).right.pull (tensorGenerator T (r • A) n) =
      r • ((T.split n).left.pull A + (T.split n).right.pull (tensorGenerator T A n))
    rw [ih, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, smul_add]

/-- Compressing every leg of the exponential of the ordered generator gives
the tensor power of the compressed one-particle exponential. -/
theorem tensorGenerator_exp_compress (T₀ : TensorModel K) (V : Iso K H)
    (W : ∀ n, Iso (T₀.carrier n) (T.carrier n))
    (hPair : ∀ n x y, W (n + 1) ((T₀.split n).pair x y) = (T.split n).pair (V x) (W n y))
    (A : Op H) (n : ℕ) :
    sandwich (W n).toContinuousLinearMap (NormedSpace.exp (tensorGenerator T A n)) =
      tensorPower T₀ (sandwich V.toContinuousLinearMap (NormedSpace.exp A)) n := by
  rw [← tensorPower_exp_eq]
  induction n with
  | zero =>
    change sandwich (W 0).toContinuousLinearMap 1 = 1
    ext x
    exact adjointIso (W 0) x
  | succ n ih =>
    change sandwich (W (n + 1)).toContinuousLinearMap
      (tensorOperator (T.split n) (NormedSpace.exp A) (tensorPower T (NormedSpace.exp A) n)) =
      tensorOperator (T₀.split n) (sandwich V.toContinuousLinearMap (NormedSpace.exp A))
        (tensorPower T₀ (sandwich V.toContinuousLinearMap (NormedSpace.exp A)) n)
    rw [tensorOperator_compress (T.split n) (T₀.split n) V (W n) (W (n + 1)) (hPair n), ih]

/-- Ordered tensor coordinates for the compressed square of the two hard
sectors. The count decomposition itself is supplied on the full effect. -/
theorem eight_nine_exponential_compression {G : Hilbert} (T₀ : TensorModel K) (V : Iso K H)
    (W : ∀ n, Iso (T₀.carrier n) (T.carrier n))
    (hPair : ∀ n x y, W (n + 1) ((T₀.split n).pair x y) = (T.split n).pair (V x) (W n y))
    (B : Op H) (l : ℝ) (J_H E : Op G)
    (I₈ : G.E →L[ℂ] (T₀.carrier 8).E) (I₉ : G.E →L[ℂ] (T₀.carrier 9).E)
    (hE : J_H * (E * star E) * J_H =
      sandwich ((W 8).toContinuousLinearMap.comp I₈)
        (NormedSpace.exp ((-2 * l) • tensorGenerator T B 8)) +
      sandwich ((W 9).toContinuousLinearMap.comp I₉)
        (NormedSpace.exp ((-2 * l) • tensorGenerator T B 9))) :
    let A := sandwich V.toContinuousLinearMap (NormedSpace.exp ((-2 * l) • B))
    J_H * (E * star E) * J_H =
      sandwich I₈ (tensorPower T₀ A 8) + sandwich I₉ (tensorPower T₀ A 9) := by
  dsimp only
  have hComp (n : ℕ) (I : G.E →L[ℂ] (T₀.carrier n).E) (D : Op (T.carrier n)) :
      sandwich ((W n).toContinuousLinearMap.comp I) D =
        sandwich I (sandwich (W n).toContinuousLinearMap D) := by
    apply operatorDiag
    intro x
    rw [sandwichEntry, sandwichEntry, sandwichEntry]
    rfl
  rw [hE, hComp, hComp, ← tensorGenerator_real_smul, ← tensorGenerator_real_smul,
    tensorGenerator_exp_compress T T₀ V W hPair, tensorGenerator_exp_compress T T₀ V W hPair]

theorem tensorPower_project {P : Op H} (hP : IsStarProjection P) (n : ℕ) :
    IsStarProjection (tensorPower T P n) := by
  induction n with
  | zero => exact IsStarProjection.one _
  | succ n ih => exact tensorOperator_project _ hP ih

/-- If the one-leg squared effect is dominated by the affine threshold
projection, all tensor powers have the same rejection constant. -/
theorem tensorPower_threshold {A P : Op H} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hA₀ : 0 ≤ A) (hP : IsStarProjection P)
    (hA : A ≤ a • (1 : Op H) + (1 - a) • P) (n : ℕ) :
    tensorPower T A n ≤ a • (1 : Op (T.carrier n)) + (1 - a) • tensorPower T P n := by
  have hAn (n : ℕ) : 0 ≤ tensorPower T A n := by
    induction n with
    | zero => exact zero_le_one
    | succ n ih => exact tensorOperator_nonneg _ hA₀ ih
  induction n with
  | zero =>
    change (1 : Op (T.carrier 0)) ≤ a • 1 + (1 - a) • 1
    rw [← add_smul, show a + (1 - a) = 1 by ring, one_smul]
  | succ n ih =>
    exact (tensorOperator_mono (T.split n) (affineProjection_nonneg ha hP.nonneg)
      (hAn n) hA ih).trans
        (affineProjection_tensor_le (T.split n) ha hP (tensorPower_project T hP n))

/-- A rank-r one-particle projection has ordered tensor rank at most r to
the particle count. The same bound persists on restriction to symmetric sectors. -/
theorem tensorPower_finite_range (P : Op H) [FiniteDimensional ℂ P.toLinearMap.range] (n : ℕ) :
    FiniteDimensional ℂ (tensorPower T P n).toLinearMap.range ∧
      Module.finrank ℂ (tensorPower T P n).toLinearMap.range ≤
        (Module.finrank ℂ P.toLinearMap.range) ^ n := by
  induction n with
  | zero =>
    have hdim : Module.finrank ℂ (T.carrier 0).E = 1 := by
      simpa only [finrank_euclideanSpace, Fintype.card_unit] using
        T.vacuum.toLinearEquiv.finrank_eq.symm
    let : FiniteDimensional ℂ (T.carrier 0).E := FiniteDimensional.of_finrank_pos (by rw [hdim]; decide)
    change FiniteDimensional ℂ (1 : Op (T.carrier 0)).toLinearMap.range ∧
      Module.finrank ℂ (1 : Op (T.carrier 0)).toLinearMap.range ≤ _
    refine ⟨inferInstance, ?_⟩
    exact (LinearMap.finrank_range_le _).trans (by rw [hdim, pow_zero])
  | succ n ih =>
    let : FiniteDimensional ℂ (tensorPower T P n).toLinearMap.range := ih.1
    obtain ⟨hf, hr⟩ := tensorOperator_finite_range (T.split n) P (tensorPower T P n)
    refine ⟨hf, hr.trans ?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ih.2

private theorem sandwich_nonneg (V : H.E →L[ℂ] K.E) {A : Op K} (hA : 0 ≤ A) :
    0 ≤ sandwich V A :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp hA).adjoint_conj V)

private theorem sandwich_mono (V : H.E →L[ℂ] K.E) {A B : Op K} (h : A ≤ B) :
    sandwich V A ≤ sandwich V B := by
  have hp := sandwich_nonneg V (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at hp

private theorem sandwich_band (V : Iso K H) (A : Op H) :
    sandwich V.toContinuousLinearMap (projector V * A * projector V) =
      sandwich V.toContinuousLinearMap A := by
  apply operatorDiag
  intro x
  rw [sandwichEntry, sandwichEntry, mul_apply_eq_comp, mul_apply_eq_comp]
  change ⟪V x, projector V (A (projector V (V x)))⟫_ℂ = _
  have hp : projector V (V x) = V x := by
    simp only [projector, ContinuousLinearMap.comp_apply, adjointIso,
      LinearIsometry.coe_toContinuousLinearMap]
  rw [hp]
  change ⟪V x, V (V.toContinuousLinearMap.adjoint (A (V x)))⟫_ℂ = _
  rw [V.inner_map_map, V.toContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem sandwich_proj (V : Iso K H) :
    sandwich V.toContinuousLinearMap (projector V) = 1 := by
  apply operatorDiag
  intro x
  rw [sandwichEntry, one_apply_eq_self]
  change ⟪V x, V (V.toContinuousLinearMap.adjoint (V x))⟫_ℂ = _
  rw [adjointIso, V.inner_map_map]

/-- In the band Hilbert space, the compressed mask exponential is dominated
by the affine threshold projection with the sharper scalar rejection bound. -/
theorem band_mask_threshold (V : Iso K H) (β X : Op H) (P : Op K)
    (hβ : IsSelfAdjoint β) (hβ₁ : β * β ≤ 1)
    (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) (hJβ : projector V * β = projector V)
    (hP : IsStarProjection P) {θ l : ℝ} (hl : 0 ≤ l)
    (hCP : Commute (sandwich V.toContinuousLinearMap (1 - X)) P)
    (hLow : (1 - P) * sandwich V.toContinuousLinearMap (1 - X) * (1 - P) ≤ θ • (1 - P)) :
    let A := sandwich V.toContinuousLinearMap (NormedSpace.exp ((-2 * l) • (β * X * β)))
    let a := Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ
    0 ≤ A ∧ A ≤ a • (1 : Op K) + (1 - a) • P := by
  dsimp only
  have hJ : IsStarProjection (projector V) := by
    constructor
    · change projector V * projector V = projector V
      ext x
      simp only [mul_apply_eq_comp, projector, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, adjointIso]
    · exact (ContinuousLinearMap.isPositive_self_comp_adjoint V.toContinuousLinearMap).isSelfAdjoint
  have hEx := compressed_mask_exp (projector V) β X hJ hβ hβ₁ hX₀ hX₁ hJβ l
  have h := sandwich_mono V.toContinuousLinearMap hEx
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower, sandwich_band, sandwich_proj] at h
  have hUnit : sandwich V.toContinuousLinearMap (1 - X) ≤ 1 := by
    have h₁ := sandwich_mono V.toContinuousLinearMap (show 1 - X ≤ 1 from sub_le_self _ hX₀)
    have hId : sandwich V.toContinuousLinearMap (1 : Op H) = 1 := by
      ext x
      exact adjointIso V x
    exact h₁.trans_eq hId
  have hc := threshold_majorant _ P hUnit hP hCP θ hLow
  have hb : 0 ≤ 1 - Real.exp (-2 * l) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hPos := hβ.conjugate_nonneg hX₀
  have hsa := (IsSelfAdjoint.all (-2 * l)).smul (IsSelfAdjoint.of_nonneg hPos)
  refine ⟨sandwich_nonneg V.toContinuousLinearMap hsa.exp_nonneg, h.trans ?_⟩
  refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left hc hb)).trans_eq ?_
  simp only [smul_add, smul_smul]
  module

/-- Joint compression to the two physical hard counts. The three identities
specify the band, its retained threshold and the compression of the squared
effect in the ordered tensor coordinates of the two symmetric sectors. -/
theorem eight_nine_rejection {G : Hilbert} (A P : Op H) (J_H P_H E : Op G)
    (I₈ : G.E →L[ℂ] (T.carrier 8).E) (I₉ : G.E →L[ℂ] (T.carrier 9).E)
    (hJ_H : IsStarProjection J_H) (hP_H : IsStarProjection P_H) (hNested : J_H * P_H = P_H)
    (hJ : J_H = sandwich I₈ 1 + sandwich I₉ 1)
    (hP : P_H = sandwich I₈ (tensorPower T P 8) + sandwich I₉ (tensorPower T P 9))
    (hE : J_H * (E * star E) * J_H =
      sandwich I₈ (tensorPower T A 8) + sandwich I₉ (tensorPower T A 9))
    (hA₀ : 0 ≤ A) (hP₀ : IsStarProjection P) {l θ : ℝ}
    (hl : 0 ≤ l) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hA : A ≤ (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) • (1 : Op H) +
      (1 - (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ)) • P) :
    ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) ∧
      ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + θ) := by
  let p := Real.exp (-2 * l)
  let a := p + (1 - p) * θ
  have hp₀ : 0 ≤ p := Real.exp_nonneg _
  have hp₁ : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨add_nonneg hp₀ (mul_nonneg (sub_nonneg.mpr hp₁) hθ.1), ?_⟩
    have hm := mul_le_mul_of_nonneg_left hθ.2 (sub_nonneg.mpr hp₁)
    simp only [mul_one] at hm
    dsimp only [a]
    linarith
  have hBound : J_H * (E * star E) * J_H ≤ a • J_H + (1 - a) • P_H := by
    rw [hE]
    refine (add_le_add (sandwich_mono I₈ (tensorPower_threshold T ha hA₀ hP₀ hA 8))
      (sandwich_mono I₉ (tensorPower_threshold T ha hA₀ hP₀ hA 9))).trans_eq ?_
    rw [hJ, hP]
    simp only [map_add, ContinuousLinearMap.map_smul_of_tower, smul_add]
    abel
  have hNorm := rejection_of_compressed_square J_H P_H E hJ_H hP_H hNested ha.1 hBound
  refine ⟨hNorm, hNorm.trans (Real.sqrt_le_sqrt ?_)⟩
  exact add_le_add le_rfl (mul_le_of_le_one_left hθ.1 (sub_le_self _ hp₀))

/-- The mask and low spectral block yield the rejection estimate on the
physical two-count band as soon as its compressed square is identified. -/
theorem eight_nine_rejection_of_mask {G : Hilbert} (T₀ : TensorModel K)
    (V : Iso K H) (β X : Op H) (P : Op K) (J_H P_H E : Op G)
    (I₈ : G.E →L[ℂ] (T₀.carrier 8).E) (I₉ : G.E →L[ℂ] (T₀.carrier 9).E)
    (hβ : IsSelfAdjoint β) (hβ₁ : β * β ≤ 1)
    (hX₀ : 0 ≤ X) (hX₁ : X ≤ 1) (hJβ : projector V * β = projector V)
    (hJ_H : IsStarProjection J_H) (hP_H : IsStarProjection P_H) (hNested : J_H * P_H = P_H)
    (hJ : J_H = sandwich I₈ 1 + sandwich I₉ 1)
    (hP : P_H = sandwich I₈ (tensorPower T₀ P 8) + sandwich I₉ (tensorPower T₀ P 9))
    (hP₀ : IsStarProjection P) {l θ : ℝ} (hl : 0 ≤ l) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hCP : Commute (sandwich V.toContinuousLinearMap (1 - X)) P)
    (hLow : (1 - P) * sandwich V.toContinuousLinearMap (1 - X) * (1 - P) ≤ θ • (1 - P))
    (hE :
      let A := sandwich V.toContinuousLinearMap (NormedSpace.exp ((-2 * l) • (β * X * β)))
      J_H * (E * star E) * J_H =
        sandwich I₈ (tensorPower T₀ A 8) + sandwich I₉ (tensorPower T₀ A 9)) :
    ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + (1 - Real.exp (-2 * l)) * θ) ∧
      ‖(J_H - P_H) * E‖ ≤ Real.sqrt (Real.exp (-2 * l) + θ) := by
  obtain ⟨hA₀, hA⟩ := band_mask_threshold V β X P hβ hβ₁ hX₀ hX₁ hJβ hP₀ hl hCP hLow
  exact eight_nine_rejection T₀ _ P J_H P_H E I₈ I₉ hJ_H hP_H hNested hJ hP hE hA₀ hP₀ hl hθ hA

private theorem sandwich_range_le (I : H.E →L[ℂ] K.E) (A : Op K) :
    (sandwich I A).toLinearMap.range ≤ A.toLinearMap.range.map I.adjoint.toLinearMap := by
  rintro _ ⟨v, rfl⟩
  exact ⟨A (I v), ⟨I v, rfl⟩, rfl⟩

/-- Compressing the two tensor thresholds to the physical symmetric sectors
does not increase their combined rank. -/
theorem eight_nine_threshold_rank {G : Hilbert} (P : Op H) (P_H : Op G)
    [FiniteDimensional ℂ P.toLinearMap.range]
    (I₈ : G.E →L[ℂ] (T.carrier 8).E) (I₉ : G.E →L[ℂ] (T.carrier 9).E)
    (hP : P_H = sandwich I₈ (tensorPower T P 8) + sandwich I₉ (tensorPower T P 9)) :
    FiniteDimensional ℂ P_H.toLinearMap.range ∧
      Module.finrank ℂ P_H.toLinearMap.range ≤
        (Module.finrank ℂ P.toLinearMap.range) ^ 8 + (Module.finrank ℂ P.toLinearMap.range) ^ 9 := by
  let A := tensorPower T P 8
  let B := tensorPower T P 9
  have hA := tensorPower_finite_range T P 8
  have hB := tensorPower_finite_range T P 9
  let : FiniteDimensional ℂ A.toLinearMap.range := hA.1
  let : FiniteDimensional ℂ B.toLinearMap.range := hB.1
  let S := A.toLinearMap.range.map I₈.adjoint.toLinearMap
  let U := B.toLinearMap.range.map I₉.adjoint.toLinearMap
  let : FiniteDimensional ℂ S := inferInstanceAs (FiniteDimensional ℂ (A.toLinearMap.range.map _))
  let : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ (B.toLinearMap.range.map _))
  have hRange : P_H.toLinearMap.range ≤ S ⊔ U := by
    rw [hP]
    change ((sandwich I₈ A).toLinearMap + (sandwich I₉ B).toLinearMap).range ≤ S ⊔ U
    exact (LinearMap.range_add_le _ _).trans (sup_le_sup (sandwich_range_le I₈ A) (sandwich_range_le I₉ B))
  have hS : Module.finrank ℂ S ≤ (Module.finrank ℂ P.toLinearMap.range) ^ 8 :=
    (Submodule.finrank_map_le I₈.adjoint.toLinearMap A.toLinearMap.range).trans hA.2
  have hU : Module.finrank ℂ U ≤ (Module.finrank ℂ P.toLinearMap.range) ^ 9 :=
    (Submodule.finrank_map_le I₉.adjoint.toLinearMap B.toLinearMap.range).trans hB.2
  refine ⟨Submodule.finiteDimensional_of_le hRange, (Submodule.finrank_mono hRange).trans ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq S U
  omega

/-- A finite positive one-particle trace bounds the number of modes above the
threshold by its trace divided by the threshold. -/
theorem threshold_mode_count {ι : Type} (weight : ι → ℝ) (hweight : ∀ i, 0 ≤ weight i)
    (hSum : Summable weight) {θ : ℝ} (hθ : 0 < θ) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ θ ≤ weight i) ∧ (s.card : ℝ) ≤ (∑' i, weight i) / θ := by
  let cutoff := {i | θ ≤ weight i}
  have hTest (s : Finset ι) (hs : (s : Set ι) ⊆ cutoff) : (s.card : ℝ) ≤ (∑' i, weight i) / θ := by
    apply (le_div_iff₀ hθ).mpr
    calc
      _ = ∑ _ ∈ s, θ := by simp
      _ ≤ ∑ i ∈ s, weight i := Finset.sum_le_sum fun i hi => hs hi
      _ ≤ _ := hSum.sum_le_tsum _ (fun i _ => hweight i)
  have hf : cutoff.Finite := by
    by_contra hfin
    obtain ⟨n, hn⟩ := exists_nat_gt ((∑' i, weight i) / θ)
    obtain ⟨s, hs, hn'⟩ := Set.Infinite.exists_subset_card_eq hfin n
    exact (not_le_of_gt hn) (hn' ▸ hTest s hs)
  exact ⟨hf.toFinset, fun _ => hf.mem_toFinset, hTest hf.toFinset hf.coe_toFinset.le⟩

/-- An integral-kernel representation bounds the one-particle trace by the
integrated squared norm of its rows. Applied to the band and interior masks,
this is the one-particle phase-volume estimate. -/
theorem phase_volume_trace_of_rows {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (row : X → H.E)
    (hA : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ)
    (hRow : Integrable (fun q => ‖row q‖ ^ 2) μ)
    {ι : Type} (b : HilbertBasis ι ℂ H.E) :
    Summable (fun i => ‖A (b i)‖ ^ 2) ∧
      (∑' i, ‖A (b i)‖ ^ 2) ≤ ∫ q, ‖row q‖ ^ 2 ∂μ := by
  have hNorm (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
    have hf : ‖f‖ = Real.sqrt (∫ q, ‖f q‖ ^ 2 ∂μ) := by
      change lpNorm (⇑f) 2 μ = _
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable f)]
      norm_num [Real.sqrt_eq_rpow, Real.rpow_two]
    rw [hf, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hIntegrable (f : Lp ℂ 2 μ) : Integrable (fun q => ‖f q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hFinite (s : Finset ι) : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ ∫ q, ‖row q‖ ^ 2 ∂μ := by
    simp_rw [hNorm]
    rw [← integral_finsetSum _ (fun i _ => hIntegrable (A (b i)))]
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hIntegrable (A (b i)))) hRow
    have hAE : ∀ᵐ q ∂μ, ∀ i : s, A (b i.val) q = ⟪row q, b i.val⟫_ℂ :=
      ae_all_iff.mpr fun i => hA (b i.val)
    filter_upwards [hAE] with q hq
    calc
      _ = ∑ i ∈ s, ‖⟪b i, row q⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hq ⟨i, hi⟩, norm_inner_symm]
      _ ≤ _ := b.orthonormal.sum_inner_products_le (s := s) _
  have hSum := summable_of_sum_le (fun i => sq_nonneg ‖A (b i)‖) hFinite
  exact ⟨hSum, hSum.tsum_le_of_sum_le hFinite⟩

private theorem nonneg_of_eigenbasis {ι : Type} (b : HilbertBasis ι ℂ H.E) (A : Op H)
    (hA : IsSelfAdjoint A) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hEigen : ∀ i, A (b i) = (w i : ℂ) • b i) : 0 ≤ A := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨hA, fun x => ?_⟩
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner (A x) x)
  change 0 ≤ (⟪A x, x⟫_ℂ).re
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro i
  have he := diagonalSquares (b i) x
  rw [InnerProductSpace.rankOne_apply, inner_smul_right] at he
  change 0 ≤ (⟪A x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re
  rw [← A.adjoint_inner_right, hA.adjoint_eq, hEigen, inner_smul_right]
  rw [show (w i : ℂ) * ⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ =
    (w i : ℂ) * (⟪b i, x⟫_ℂ * ⟪x, b i⟫_ℂ) by ring, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hw i) (sq_nonneg _)

/-- A positive summable diagonal in an actual Hilbert eigenbasis supplies the
finite-rank threshold, its rank allowance, and the low spectral block bound. -/
theorem spectral_threshold_of_eigenbasis {ι : Type} (b : HilbertBasis ι ℂ H.E) (C : Op H)
    (hC : IsSelfAdjoint C) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hSum : Summable w)
    (hEigen : ∀ i, C (b i) = (w i : ℂ) • b i) {θ : ℝ} (hθ : 0 < θ) :
    ∃ P : Op H, IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ (∑' i, w i) / θ := by
  obtain ⟨s, hs, hCard⟩ := threshold_mode_count w hw hSum hθ
  let P := truncate b s
  have hOn i : P (b i) = if i ∈ s then b i else 0 := by
    rw [show P = truncate b s from rfl, truncateApply]
    simp [orthonormal_iff_ite.mp b.orthonormal]
  have hTotal : Total (fun i => b i) := QG.Spectral.basisTotal b
  have hPsa : IsSelfAdjoint P := by
    change (truncate b s).adjoint = truncate b s
    simp only [truncate, map_sum, InnerProductSpace.adjoint_rankOne]
  have hP : IsStarProjection P := by
    refine ⟨?_, hPsa⟩
    apply onTotal hTotal
    intro i
    change P (P (b i)) = P (b i)
    by_cases hi : i ∈ s <;> simp [hOn, hi]
  have hCP : Commute C P := by
    show C * P = P * C
    apply onTotal hTotal
    intro i
    change C (P (b i)) = P (C (b i))
    by_cases hi : i ∈ s <;> simp [hOn, hEigen, hi]
  let F := (1 : Op H) - P
  have hFsa : IsSelfAdjoint F := hP.one_sub.isSelfAdjoint
  let D := θ • F - F * C * F
  have hD : IsSelfAdjoint D := by
    refine ((IsSelfAdjoint.all θ).smul hFsa).sub ?_
    change star (F * C * F) = F * C * F
    simp only [star_mul, hFsa.star_eq, hC.star_eq, mul_assoc]
  let wd (i : ι) := if i ∈ s then 0 else θ - w i
  have hDiag i : D (b i) = (wd i : ℂ) • b i := by
    have hF : F (b i) = if i ∈ s then 0 else b i := by
      by_cases hi : i ∈ s <;> simp [F, hOn, hi]
    by_cases hi : i ∈ s
    · simp [D, wd, hF, hi, mul_apply_eq_comp]
    · simp only [D, sub_apply, smul_apply,
        mul_apply_eq_comp, wd, ite_eq_right hi, hF, hEigen, map_smul, Complex.ofReal_sub]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) θ (b i), sub_smul]
      rfl
  have hwDiag i : 0 ≤ wd i := by
    by_cases hi : i ∈ s
    · simp [wd, hi]
    · simpa only [wd, ite_eq_right hi] using
        sub_nonneg.mpr (le_of_lt (lt_of_not_ge (mt (hs i).mpr hi)))
  have hlow : F * C * F ≤ θ • F := sub_nonneg.mp (nonneg_of_eigenbasis b D hD wd hwDiag hDiag)
  let M := Submodule.span ℂ (Set.range (fun i : s => b i.val))
  let : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hRange : P.toLinearMap.range ≤ M := by
    rintro _ ⟨x, rfl⟩
    change truncate b s x ∈ M
    rw [truncateApply]
    exact M.sum_mem fun j hj => M.smul_mem _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hRank : Module.finrank ℂ P.toLinearMap.range ≤ s.card :=
    (Submodule.finrank_mono hRange).trans (by
      change Set.finrank ℂ (Set.range (fun i : s => b i.val)) ≤ _
      simpa only [Fintype.card_coe] using finrank_range_le_card (R := ℂ) (fun i : s => b i.val))
  have hRank' : (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ (s.card : ℝ) := by
    exact_mod_cast hRank
  exact ⟨P, hP, hCP, hlow, Submodule.finiteDimensional_of_le hRange, hRank'.trans hCard⟩

/-- The one-particle phase-volume bound supplies the finite-rank spectral
threshold when the interior compression is the square of the kernel read. -/
theorem spectral_threshold_of_rows {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (row : X → H.E)
    (hA : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ)
    (hRow : Integrable (fun q => ‖row q‖ ^ 2) μ)
    {ι : Type} (b : HilbertBasis ι ℂ H.E) (C : Op H) (w : ι → ℝ)
    (hC : C = A.adjoint.comp A) (hEigen : ∀ i, C (b i) = (w i : ℂ) • b i)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ P : Op H, IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ (∫ q, ‖row q‖ ^ 2 ∂μ) / θ := by
  have hw (i : ι) : w i = ‖A (b i)‖ ^ 2 := by
    have hInner : ⟪b i, C (b i)⟫_ℂ = ((‖A (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hC, ContinuousLinearMap.comp_apply, A.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      change ((‖A (b i)‖ : ℂ) ^ 2) = _
      rw [Complex.ofReal_pow]
    rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one,
      RCLike.ofReal_one, one_pow, mul_one] at hInner
    exact congrArg Complex.re hInner
  obtain ⟨hSum, hTrace⟩ := phase_volume_trace_of_rows A row hA hRow b
  have hCsa : IsSelfAdjoint C := hC.symm ▸ (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSelfAdjoint
  obtain ⟨P, hP, hCP, hLow, hFinite, hRank⟩ :=
    spectral_threshold_of_eigenbasis b C hCsa w (fun i => hw i ▸ sq_nonneg _)
      (hSum.congr (fun i => (hw i).symm)) hEigen hθ
  simp_rw [hw] at hRank
  exact ⟨P, hP, hCP, hLow, hFinite,
    hRank.trans (div_le_div_of_nonneg_right hTrace hθ.le)⟩

private theorem exists_compact_eigenbasis (C : Op H) (hC : IsSelfAdjoint C)
    (hCompact : IsCompactOperator C) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ H.E) (w : ι → ℝ),
      ∀ i, C (b i) = (w i : ℂ) • b i := by
  let M (z : ℂ) := Module.End.eigenspace C.toLinearMap z
  have hClosed (z : ℂ) : IsClosed (M z : Set H.E) := by
    change IsClosed (Module.End.eigenspace C.toLinearMap z : Set H.E)
    rw [Module.End.eigenspace_def]
    change IsClosed ((C - z • 1 : Op H).toLinearMap.ker : Set H.E)
    exact (C - z • 1 : Op H).isClosed_ker
  let (z : ℂ) : CompleteSpace (M z) := (hClosed z).completeSpace_coe
  have hBasis (z : ℂ) : ∃ s : Set (M z), Nonempty (HilbertBasis s ℂ (M z)) := by
    obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ (M z)
    exact ⟨s, ⟨b⟩⟩
  choose index bases using hBasis
  let d (z : ℂ) : HilbertBasis (index z) ℂ (M z) := (bases z).some
  let ι := Sigma fun z => ↥(index z)
  let v (i : ι) : H.E := d i.1 i.2
  have hOrtho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨z, i⟩ ⟨z', j⟩
    by_cases hz : z = z'
    · subst z'
      have h : (⟨z, i⟩ : ι) = ⟨z, j⟩ ↔ i = j := by
        constructor
        · intro he
          exact eq_of_heq (Sigma.mk.inj he).2
        · rintro rfl
          rfl
      rw [if_congr h rfl rfl]
      exact orthonormal_iff_ite.mp (d z).orthonormal i j
    · have hne : (⟨z, i⟩ : ι) ≠ ⟨z', j⟩ := fun he => hz (congrArg Sigma.fst he)
      rw [ite_eq_right hne]
      exact hC.isSymmetric.orthogonalFamily_eigenspaces hz (d z i) (d z' j)
  have hDense : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [← C.orthogonalComplement_iSup_eigenspaces_eq_bot hCompact hC.isSymmetric]
    apply le_antisymm
    · rw [← Submodule.orthogonal_closure]
      apply Submodule.orthogonal_le
      apply iSup_le
      intro z y hy
      let D := Submodule.span ℂ (Set.range v)
      let U := D.topologicalClosure.comap (M z).subtype
      have hU : IsClosed (U : Set (M z)) := by
        change IsClosed ((M z).subtype ⁻¹' (D.topologicalClosure : Set H.E))
        exact isClosed_closure.preimage continuous_subtype_val
      have hSpan : Submodule.span ℂ (Set.range (d z)) ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact D.le_topologicalClosure (Submodule.subset_span ⟨⟨z, i⟩, rfl⟩)
      have hAll := (d z).dense_span.ge.trans (Submodule.topologicalClosure_minimal _ hSpan hU)
      exact hAll (show (⟨y, hy⟩ : M z) ∈ (⊤ : Submodule ℂ (M z)) from trivial)
    · apply Submodule.orthogonal_le
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨z, i⟩, rfl⟩
      exact (le_iSup M z) (d z i).property
  let b := HilbertBasis.mkOfOrthogonalEqBot hOrtho hDense
  refine ⟨ι, b, fun i => i.1.re, ?_⟩
  intro i
  rw [show b i = v i from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hOrtho hDense) i]
  have he : C (v i) = i.1 • v i := Module.End.mem_eigenspace_iff.mp (d i.1 i.2).property
  have hne : v i ≠ 0 := fun hi => by simpa [hi] using hOrtho.norm_eq_one i
  have hz := hC.isSymmetric.conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨(d i.1 i.2).property, hne⟩)
  have hz' : ((i.1.re : ℝ) : ℂ) = i.1 := Complex.ext rfl
    (by simpa only [Complex.ofReal_im] using (Complex.conj_eq_iff_im.mp hz).symm)
  rw [he, hz']

private theorem compact_gram_of_rows {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (row : X → H.E)
    (hA : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ)
    (hMeas : AEStronglyMeasurable row μ) (hRow : Integrable (fun q => ‖row q‖ ^ 2) μ) :
    IsCompactOperator (A.adjoint.comp A) := by
  let S := compactOperator (RingHom.id ℂ) H.E H.E
  have hClosed : IsClosed (S : Set (Op H)) := isClosed_setOfPred_isCompactOperator
  let : CompleteSpace S := hClosed.completeSpace_coe
  let F (q : X) : Op H := InnerProductSpace.rankOne ℂ (row q) (row q)
  have hCompact (q : X) : F q ∈ S := by
    change IsCompactOperator (InnerProductSpace.rankOne ℂ (row q) (row q))
    rw [InnerProductSpace.rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (row q))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (row q))
  let f (q : X) : S := ⟨F q, hCompact q⟩
  have hCont : Continuous (fun v : H.E => InnerProductSpace.rankOne ℂ v v) :=
    (ContinuousLinearMap.smulRightL ℂ H.E H.E).continuous₂.comp₂ (innerSL ℂ).continuous continuous_id
  have hf : Integrable f μ := by
    apply hRow.mono'
    · exact Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
        (hCont.comp_aestronglyMeasurable hMeas)
    · exact Eventually.of_forall (fun q => by
        change ‖InnerProductSpace.rankOne ℂ (row q) (row q)‖ ≤ ‖row q‖ ^ 2
        rw [InnerProductSpace.norm_rankOne, pow_two])
  have hF : Integrable F μ := S.subtypeL.integrable_comp hf
  have hIntegral : (∫ q, F q ∂μ) = A.adjoint.comp A := by
    ext1 x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.integral_apply hF, ContinuousLinearMap.comp_apply,
      A.adjoint_inner_right, MeasureTheory.L2.inner_def]
    change (innerSL ℂ y) (∫ q, (ContinuousLinearMap.apply ℂ H.E x) (F q) ∂μ) = _
    rw [← (innerSL ℂ y).integral_comp_comm ((ContinuousLinearMap.apply ℂ H.E x).integrable_comp hF)]
    apply integral_congr_ae
    filter_upwards [hA x, hA y] with q hx hy
    change ⟪y, InnerProductSpace.rankOne ℂ (row q) (row q) x⟫_ℂ = ⟪A y q, A x q⟫_ℂ
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, hx, hy, RCLike.inner_apply]
    exact congrArg (⟪row q, x⟫_ℂ * ·) (inner_conj_symm y (row q)).symm
  rw [← hIntegral, show (∫ q, F q ∂μ) = S.subtypeL (∫ q, f q ∂μ) from
    S.subtypeL.integral_comp_comm hf]
  exact (∫ q, f q ∂μ).property

private theorem rows_aestronglyMeasurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (row : X → H.E)
    (hA : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ) : AEStronglyMeasurable row μ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H.E
  let : Countable ι := QG.Registration.countableBasisIndex b
  let F (s : Finset ι) (q : X) : H.E := ∑ i ∈ s, ⟪b i, row q⟫_ℂ • b i
  apply aestronglyMeasurable_of_tendsto_ae atTop (f := F)
  · intro s
    apply s.aestronglyMeasurable_fun_sum
    intro i _
    have hi := ((Lp.aestronglyMeasurable (A (b i))).congr (hA (b i))).star
    change AEStronglyMeasurable (fun q => star ⟪row q, b i⟫_ℂ) μ at hi
    have h' : AEStronglyMeasurable (fun q => ⟪b i, row q⟫_ℂ) μ := by
      convert hi using 1
      ext q
      exact (inner_conj_symm (b i) (row q)).symm
    exact h'.smul aestronglyMeasurable_const
  · exact Eventually.of_forall fun q => by
      change HasSum (fun i => ⟪b i, row q⟫_ℂ • b i) (row q)
      simpa only [b.repr_apply_apply] using (b.hasSum_repr (row q))

/-- The square-integrable row of the compressed interior read supplies the
spectral threshold and its phase-volume rank bound on the original band. -/
theorem spectral_threshold_of_integrable_rows {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (row : X → H.E)
    (hA : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ)
    (hRow : Integrable (fun q => ‖row q‖ ^ 2) μ)
    {θ : ℝ} (hθ : 0 < θ) :
    let C := A.adjoint.comp A
    ∃ P : Op H, IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ (∫ q, ‖row q‖ ^ 2 ∂μ) / θ := by
  obtain ⟨ι, b, w, hEigen⟩ := exists_compact_eigenbasis (A.adjoint.comp A)
    (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSelfAdjoint
    (compact_gram_of_rows A row hA (rows_aestronglyMeasurable A row hA) hRow)
  exact spectral_threshold_of_rows A row hA hRow b _ w rfl hEigen hθ

/-- A bound on the norm of each kernel row and a finite spatial support give
the rank allowance directly in the original measure. -/
theorem spectral_threshold_of_bounded_rows {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : H.E →L[ℂ] Lp ℂ 2 μ) (row : X → H.E)
    (hA : ∀ v, A v =ᵐ[μ] fun q => ⟪row q, v⟫_ℂ)
    {s : Set X} (hs : MeasurableSet s) (hμ : μ s < ∞) {M : ℝ}
    (hBound : ∀ᵐ q ∂μ, ‖row q‖ ^ 2 ≤ s.indicator (fun _ => M) q) {θ : ℝ} (hθ : 0 < θ) :
    let C := A.adjoint.comp A
    ∃ P : Op H, IsStarProjection P ∧ Commute C P ∧
      (1 - P) * C * (1 - P) ≤ θ • (1 - P) ∧
      FiniteDimensional ℂ P.toLinearMap.range ∧
      (Module.finrank ℂ P.toLinearMap.range : ℝ) ≤ M * (μ s).toReal / θ := by
  let : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hInd : Integrable (s.indicator (fun _ => M)) μ :=
    (integrable_indicator_iff hs).mpr (integrable_const (μ := μ.restrict s) M)
  have hRow : Integrable (fun q => ‖row q‖ ^ 2) μ := by
    apply hInd.mono' ((rows_aestronglyMeasurable A row hA).norm.pow 2)
    filter_upwards [hBound] with q h
    change ‖‖row q‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h
  have hIntegral := integral_mono_ae hRow hInd hBound
  rw [integral_indicator_const _ hs] at hIntegral
  obtain ⟨P, hP, hCP, hBelow, hFinite, hRank⟩ :=
    spectral_threshold_of_integrable_rows A row hA hRow hθ
  exact ⟨P, hP, hCP, hBelow, hFinite,
    hRank.trans (div_le_div_of_nonneg_right (by simpa [Measure.real, mul_comm] using hIntegral) hθ.le)⟩

end QG.Scalar.Binding.PressureHardExterior
