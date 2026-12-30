import QG.Scalar.BlackHoles.Records.Memory.JoinFixedNumberRotation
import QG.Recognition.Normal
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Positive second quantization on a finite number sector. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {ι : Type} [Fintype ι]

private structure FixedNumberFirstLeg (ι : Type) [Fintype ι] (n : ℕ) where
  tensor : Hilbert
  split : Split (Register ι) (Register (FixedNumberString ι n)) tensor
  encode : Iso (Register (FixedNumberString ι (n + 1))) tensor
  powers : ∀ z, encode (fixedNumberPower (n + 1) z) = split.pair z (fixedNumberPower n z)

private def fixedNumberFirstLeg (n : ℕ) : FixedNumberFirstLeg ι n :=
  Classical.choice (by
    obtain ⟨H, ⟨J⟩⟩ := hasSplit (Register ι) (Register (FixedNumberString ι n))
    let F := fixedNumberPower (ι := ι) (n + 1)
    let G (z : (Register ι).E) := J.pair z (fixedNumberPower n z)
    have hgram : Matrix.gram ℂ F = Matrix.gram ℂ G := by
      ext z w
      change ⟪fixedNumberPower (n + 1) z, fixedNumberPower (n + 1) w⟫_ℂ =
        ⟪J.pair z (fixedNumberPower n z), J.pair w (fixedNumberPower n w)⟫_ℂ
      rw [J.inner, fixedNumberPower_inner, fixedNumberPower_inner, pow_succ, mul_comm]
    let V := (Finsupp.linearCombination ℂ G).extendOfIsometry (fixedNumberPower_total (n + 1))
      (QG.Registration.combination_norm hgram.symm)
    refine ⟨⟨H, J, V, fun z => ?_⟩⟩
    have hv := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ G)
      (fixedNumberPower_total (n + 1)) (QG.Registration.combination_norm hgram.symm) (Finsupp.single z 1)
    simpa only [Finsupp.linearCombination_single, one_smul] using hv)

/-- The sum of the one-particle price on the symmetric sector of exactly
`n+1` particles. It is the compression of the first tensor leg, multiplied
by the particle number. -/
def fixedNumberPrice (n : ℕ) :
    Op (Register ι) →L[ℂ] Op (Register (FixedNumberString ι (n + 1))) :=
  let J := fixedNumberFirstLeg (ι := ι) n
  (n + 1 : ℂ) • ((sandwich J.encode.toContinuousLinearMap).comp J.split.left.pull)

theorem fixedNumberPrice_kernel (n : ℕ) (T : Op (Register ι)) (z w : (Register ι).E) :
    ⟪fixedNumberPower (n + 1) z, fixedNumberPrice n T (fixedNumberPower (n + 1) w)⟫_ℂ =
      (n + 1 : ℂ) * (⟪z, T w⟫_ℂ * ⟪z, w⟫_ℂ ^ n) := by
  let J := fixedNumberFirstLeg (ι := ι) n
  change ⟪fixedNumberPower (n + 1) z, (n + 1 : ℂ) •
    sandwich J.encode.toContinuousLinearMap (J.split.left.pull T) (fixedNumberPower (n + 1) w)⟫_ℂ = _
  rw [inner_smul_right, sandwichEntry]
  change (n + 1 : ℂ) * ⟪J.encode (fixedNumberPower (n + 1) z),
    J.split.left.pull T (J.encode (fixedNumberPower (n + 1) w))⟫_ℂ = _
  rw [J.powers, J.powers, J.split.first, J.split.inner, fixedNumberPower_inner]

/-- A reduction of the positive one-particle heat form remains a
reduction on the entire fixed-number sector, including coherences. -/
theorem fixedNumberPrice_mono (n : ℕ) {T U : Op (Register ι)} (h : T ≤ U) :
    fixedNumberPrice n T ≤ fixedNumberPrice n U := by
  let J := fixedNumberFirstLeg (ι := ι) n
  rw [← sub_nonneg, ← map_sub]
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  intro v
  have hpos : (U - T).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  have hp := hpos.inner_nonneg_right
  have hmat : MatrixPositive (fun _ _ : Fin 1 => U - T) := by
    intro f
    simpa only [Fin.sum_univ_one] using hp (f 0)
  have hj := J.split.left.cp 1 (fun _ _ => U - T) hmat (fun _ => J.encode v)
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hj
  have hz : 0 ≤ ⟪v, fixedNumberPrice n (U - T) v⟫_ℂ := by
    change 0 ≤ ⟪v, (n + 1 : ℂ) •
      sandwich J.encode.toContinuousLinearMap (J.split.left.pull (U - T)) v⟫_ℂ
    rw [inner_smul_right, sandwichEntry]
    exact mul_nonneg (by exact_mod_cast Nat.zero_le (n + 1)) hj
  have hr := Complex.nonneg_iff.mp hz
  rw [← inner_conj_symm (fixedNumberPrice n (U - T) v) v]
  refine ⟨Complex.ext rfl ?_, hr.1⟩
  simpa only [Complex.ofReal_im, Complex.conj_im, neg_zero] using congrArg Neg.neg hr.2

/-- The price is natural under the genuine fixed-number lift of a
one-particle rotation. -/
theorem fixedNumberPrice_pull (n : ℕ) (T : Op (Register ι))
    (U : Unitary (Register ι) (Register ι))
    (V : Unitary (Register (FixedNumberString ι (n + 1))) (Register (FixedNumberString ι (n + 1))))
    (hV : ∀ z, V (fixedNumberPower (n + 1) z) = fixedNumberPower (n + 1) (U z)) :
    isometry V.toLinearIsometry (fixedNumberPrice n T) =
      fixedNumberPrice n (isometry U.toLinearIsometry T) := by
  apply onTotal (fixedNumberPower_total (n + 1))
  intro w
  apply eqByTotal (fixedNumberPower_total (n + 1))
  intro z
  change ⟪fixedNumberPower (n + 1) z,
    sandwich V.toLinearIsometry.toContinuousLinearMap (fixedNumberPrice n T) (fixedNumberPower (n + 1) w)⟫_ℂ =
    ⟪fixedNumberPower (n + 1) z,
      fixedNumberPrice n (sandwich U.toLinearIsometry.toContinuousLinearMap T) (fixedNumberPower (n + 1) w)⟫_ℂ
  rw [sandwichEntry]
  change ⟪V (fixedNumberPower (n + 1) z), fixedNumberPrice n T (V (fixedNumberPower (n + 1) w))⟫_ℂ = _
  rw [hV, hV, fixedNumberPrice_kernel, fixedNumberPrice_kernel, U.inner_map_map, sandwichEntry]
  rfl

/-- On a diagonal one-particle operator the fixed-number price has the
literal occupation eigenvalues. The proof differentiates the repeated
tensor identity at the identity one-particle map. -/
theorem fixedNumberPrice_diagonal (n : ℕ) (T : Op (Register ι)) (price : ι → ℂ)
    (hT : ∀ w j, (T w).ofLp j = price j * w.ofLp j) :
    fixedNumberPrice n T =
      ∑ a : FixedNumberString ι (n + 1),
        (∑ j, (a.val j : ℂ) * price j) • diag a := by
  apply onTotal (fixedNumberPower_total (n + 1))
  intro w
  apply eqByTotal (fixedNumberPower_total (n + 1))
  intro z
  let F (s : ℂ) := ⟪fixedNumberPower (n + 1) z, fixedNumberPower (n + 1) (w + s • T w)⟫_ℂ
  have hF : HasDerivAt F ((n + 1 : ℂ) * (⟪z, T w⟫_ℂ * ⟪z, w⟫_ℂ ^ n)) 0 := by
    have he (s : ℂ) : F s = (⟪z, w⟫_ℂ + s * ⟪z, T w⟫_ℂ) ^ (n + 1) := by
      dsimp only [F]
      rw [fixedNumberPower_inner, inner_add_right, inner_smul_right]
    rw [funext he]
    have hd := (((hasDerivAt_id (0 : ℂ)).mul_const ⟪z, T w⟫_ℂ).const_add ⟪z, w⟫_ℂ).fun_pow (n + 1)
    simpa only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      zero_mul, add_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using hd
  have hcoord (s : ℂ) (a : FixedNumberString ι (n + 1)) :
      (fixedNumberPower (n + 1) (w + s • T w)).ofLp a =
        (∏ j, (1 + s * price j) ^ a.val j) * (fixedNumberPower (n + 1) w).ofLp a := by
    have hk (j : ι) : (w + s • T w).ofLp j = (1 + s * price j) * w.ofLp j := by
      change w.ofLp j + s * (T w).ofLp j = _
      rw [hT]
      ring
    simp only [fixedNumberPower, WithLp.ofLp_toLp, hk, mul_pow, Finset.prod_mul_distrib]
    ring
  let aPrice (a : FixedNumberString ι (n + 1)) := ∑ j, (a.val j : ℂ) * price j
  have hp (a : FixedNumberString ι (n + 1)) :
      HasDerivAt (fun s => ∏ j, (1 + s * price j) ^ a.val j) (aPrice a) 0 := by
    have hr (j : ι) :
        HasDerivAt (fun s => (1 + s * price j) ^ a.val j) ((a.val j : ℂ) * price j) 0 := by
      have hd := (((hasDerivAt_id (0 : ℂ)).mul_const (price j)).const_add 1).fun_pow (a.val j)
      simpa using hd
    simpa [aPrice] using HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hr j)
  have hOther : HasDerivAt F
      (∑ a : FixedNumberString ι (n + 1),
        star ((fixedNumberPower (n + 1) z).ofLp a) *
          (aPrice a * (fixedNumberPower (n + 1) w).ofLp a)) 0 := by
    have hFsum (s : ℂ) : F s = ∑ a : FixedNumberString ι (n + 1),
        star ((fixedNumberPower (n + 1) z).ofLp a) *
          ((∏ j, (1 + s * price j) ^ a.val j) * (fixedNumberPower (n + 1) w).ofLp a) := by
      simp only [F, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply, hcoord]
    rw [funext hFsum]
    exact HasDerivAt.fun_sum (fun a _ =>
      ((hp a).mul_const _).const_mul _)
  rw [fixedNumberPrice_kernel, hF.unique hOther, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_apply, inner_smul_right, diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply,
    inner_smul_right]
  change _ = aPrice a * (⟪ket a, fixedNumberPower (n + 1) w⟫_ℂ * ⟪fixedNumberPower (n + 1) z, ket a⟫_ℂ)
  rw [← inner_conj_symm (fixedNumberPower (n + 1) z) (ket a)]
  simp only [ket, EuclideanSpace.basisFun_inner, starRingEnd_apply]
  ring

end QG.Scalar.Records
