import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorCapture
import QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference

/-! The common terminal detector on the occupied span and its coherent
count sectors, using the one-particle omission of the actual mode list. -/

noncomputable section

open scoped ComplexOrder InnerProductSpace
open QG.ScalarModel QG.Witness QG.Recognition
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Records (swapLegs)

namespace QG.Scalar.Evaporation

open private pull_left_mono pull_left_mul from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior
open private projection_sq_eq from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorCapture
open private tensorGenerator_band_eq inner_self_mono
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureExteriorReference

variable {H K G : Hilbert}

/-- Squared omissions of orthonormal one-particle modes can be summed once,
before forming the occupied Fock space. -/
theorem terminalSpan_rejected_sq {ι : Type*} [Fintype ι] (u : ι → H.E)
    (hu : Orthonormal ℂ u) (P : Op H) (v : H.E) (hv : v ∈ Submodule.span ℂ (Set.range u)) :
    ‖v - P v‖ ^ 2 ≤ (∑ i, ‖u i - P (u i)‖ ^ 2) * ‖v‖ ^ 2 := by
  classical
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  subst v
  have hNorm : ‖∑ i, a i • u i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hu.inner_sum]
    simp [Complex.sq_norm, Complex.normSq_apply]
  have hReject : (∑ i, a i • u i) - P (∑ i, a i • u i) =
      ∑ i, a i • (u i - P (u i)) := by
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [hReject, hNorm, mul_comm]
  calc
    _ ≤ (∑ i, ‖a i‖ * ‖u i - P (u i)‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_smul] using norm_sum_le Finset.univ (fun i => a i • (u i - P (u i)))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Compression of the detector's rejected event to the occupied span.
The quadratic bound uses the original occupied basis and no count space. -/
theorem terminalSpan_compressed_rejection {ι : Type*} [Fintype ι] (u : ι → H.E)
    (hu : Orthonormal ℂ u) {P Q : Op H} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hSpan : ∀ v, Q v ∈ Submodule.span ℂ (Set.range u)) :
    Q * (1 - P) * Q ≤ (∑ i, ‖u i - P (u i)‖ ^ 2) • (1 : Op H) := by
  let ε := ∑ i, ‖u i - P (u i)‖ ^ 2
  let A := (1 - P) * Q
  have hε : 0 ≤ ε := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : ‖A‖ ≤ Real.sqrt ε := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro v hv
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hε]
    change ‖Q v - P (Q v)‖ ^ 2 ≤ ε
    have hQnorm : ‖Q v‖ ≤ 1 := by
      exact (Q.le_opNorm v).trans (by rw [hv, mul_one]; exact hQ.norm_le)
    exact (terminalSpan_rejected_sq u hu P (Q v) (hSpan v)).trans
      (mul_le_of_le_one_right hε (pow_le_one₀ (norm_nonneg _) hQnorm))
  have hStar : star A * A = Q * (1 - P) * Q := by
    simp only [A, star_mul, hQ.isSelfAdjoint.star_eq, hP.one_sub.isSelfAdjoint.star_eq]
    rw [mul_assoc, ← mul_assoc (1 - P), hP.one_sub.isIdempotentElem.eq, ← mul_assoc]
  have hSq : ‖A‖ ^ 2 ≤ ε := by
    rw [← Real.sq_sqrt hε]
    exact pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hOrder := CStarAlgebra.star_mul_le_algebraMap_norm_sq A
  rw [hStar, Algebra.algebraMap_eq_smul_one] at hOrder
  exact hOrder.trans (smul_le_smul_of_nonneg_right hSq zero_le_one)

private theorem generator_mono (T : TensorModel H) {A B : Op H} (h : A ≤ B) (n : ℕ) :
    tensorGenerator T A n ≤ tensorGenerator T B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_le_add (pull_left_mono (T.split n) h) (pull_left_mono (swapLegs (T.split n)) ih)

private theorem generator_one (T : TensorModel H) (n : ℕ) :
    tensorGenerator T (1 : Op H) n = (n : ℝ) • (1 : Op (T.carrier n)) := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    change (T.split n).left.pull 1 + (T.split n).right.pull (tensorGenerator T (1 : Op H) n) = _
    rw [ih, (T.split n).left.total, ContinuousLinearMap.map_smul_of_tower,
      (T.split n).right.total, Nat.cast_succ, add_smul, one_smul]
    exact add_comm _ _

private theorem sandwich_mono {A B Q : Op H} (hQ : IsSelfAdjoint Q) (h : A ≤ B) :
    Q * A * Q ≤ Q * B * Q := by
  have hPos := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).adjoint_conj Q
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, hQ.adjoint_eq] at hPos
  change 0 ≤ Q * (B - A) * Q at hPos
  rwa [mul_sub, sub_mul, sub_nonneg] at hPos

/-- The comparison only needs a squared omission bound on the occupied
one-particle subspace. It applies to the entire ordered sector and remains
valid under an arbitrary Hilbert-space spectator. -/
theorem terminalCount_compressed_rejection (T : TensorModel H) {P Q : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {ε : ℝ}
    (hε : Q * (1 - P) * Q ≤ ε • (1 : Op H)) (n : ℕ) :
    tensorPower T Q n * (1 - tensorPower T P n) * tensorPower T Q n ≤
      ((n : ℝ) * ε) • tensorPower T Q n := by
  let U := tensorPower T Q n
  let A := Q * (1 - P) * Q
  have hU := tensorPower_project T hQ n
  have hA : Q * (1 - P) * Q = Q * A * Q := by
    dsimp only [A]
    rw [← mul_assoc Q (Q * (1 - P)) Q, ← mul_assoc Q Q (1 - P),
      hQ.isIdempotentElem.eq, mul_assoc (Q * (1 - P)) Q Q, hQ.isIdempotentElem.eq]
  have hGen : tensorGenerator T A n ≤ ((n : ℝ) * ε) • (1 : Op (T.carrier n)) := by
    refine (generator_mono T hε n).trans_eq ?_
    rw [tensorGenerator_real_smul, generator_one, smul_smul, mul_comm ε]
  calc
    _ ≤ U * tensorGenerator T (1 - P) n * U :=
      sandwich_mono hU.isSelfAdjoint (terminalTensor_rejection T hP n)
    _ = U * tensorGenerator T A n * U := tensorGenerator_band_eq T hQ.isIdempotentElem.eq hA n
    _ ≤ U * (((n : ℝ) * ε) • (1 : Op (T.carrier n))) * U := sandwich_mono hU.isSelfAdjoint hGen
    _ = _ := by rw [mul_smul_comm, mul_one, smul_mul_assoc, hU.isIdempotentElem.eq]

private theorem rejected_sq_of_compressed {U V : Op H} (hU : IsStarProjection U)
    (hV : IsStarProjection V) {e : ℝ} (h : U * (1 - V) * U ≤ e • U) (v : H.E)
    (hv : U v = v) : ‖v - V v‖ ^ 2 ≤ e * ‖v‖ ^ 2 := by
  have hMoment := inner_self_mono h v
  simp only [mul_apply_eq_comp, hv, smul_apply] at hMoment
  rw [← hU.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hv,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
    ← RCLike.re_eq_complex_re, RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at hMoment
  change Complex.re ⟪v, (1 - V) v⟫_ℂ ≤ _ at hMoment
  rw [← projection_sq_eq hV.one_sub] at hMoment
  simpa only [sub_apply, one_apply_eq_self] using hMoment

/-- A coherent occupied count, with any other legs kept as spectators,
has squared detector loss at most the count times the one-particle budget. -/
theorem terminalCount_rejected_sq (T : TensorModel H) {P Q : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {ε : ℝ}
    (hε : Q * (1 - P) * Q ≤ ε • (1 : Op H)) (n : ℕ) (S : Split (T.carrier n) K G)
    (v : G.E) (hv : S.left.pull (tensorPower T Q n) v = v) :
    ‖v - S.left.pull (tensorPower T P n) v‖ ^ 2 ≤ (n : ℝ) * ε * ‖v‖ ^ 2 := by
  let U := S.left.pull (tensorPower T Q n)
  let V := S.left.pull (tensorPower T P n)
  have project {A : Op (T.carrier n)} (hA : IsStarProjection A) : IsStarProjection (S.left.pull A) := by
    constructor
    · change S.left.pull A * S.left.pull A = S.left.pull A
      rw [← pull_left_mul, hA.isIdempotentElem.eq]
    · change star (S.left.pull A) = S.left.pull A
      rw [ContinuousLinearMap.star_eq_adjoint, ← pullAdjoint, hA.isSelfAdjoint.adjoint_eq]
  have hU : IsStarProjection U := project (tensorPower_project T hQ n)
  have hV : IsStarProjection V := project (tensorPower_project T hP n)
  have h := pull_left_mono S (terminalCount_compressed_rejection T hP hQ hε n)
  rw [pull_left_mul, pull_left_mul, map_sub, S.left.total, ContinuousLinearMap.map_smul_of_tower] at h
  change U * (1 - V) * U ≤ ((n : ℝ) * ε) • U at h
  exact rejected_sq_of_compressed hU hV h v hv

/-- In the actual symmetric restriction the occupied-list budget applies
to coherent superpositions within the full count sector. -/
theorem terminalSymmetric_rejected_sq_of_modes (T : TensorModel H) {ι : Type*} [Fintype ι]
    (u : ι → H.E) (hu : Orthonormal ℂ u) {P Q : Op H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hSpan : ∀ v, Q v ∈ Submodule.span ℂ (Set.range u)) {n : ℕ}
    (v : (symmetricHilbert T n).E)
    (hv : tensorPower T Q n (symmetricInclusion T n v) = symmetricInclusion T n v) :
    ‖v - onSymmetric T n (tensorPower T P n) v‖ ^ 2 ≤
      (n : ℝ) * (∑ i, ‖u i - P (u i)‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [← (symmetricInclusion T n).norm_map v, ← (symmetricInclusion T n).norm_map, map_sub,
    onSymmetric_intertwines T n _ (fun _ hv => tensorPower_preserves_symmetric T P hv)]
  exact rejected_sq_of_compressed (tensorPower_project T hQ n) (tensorPower_project T hP n)
    (terminalCount_compressed_rejection T hP hQ (terminalSpan_compressed_rejection u hu hP hQ hSpan) n)
    _ hv

end QG.Scalar.Evaporation
