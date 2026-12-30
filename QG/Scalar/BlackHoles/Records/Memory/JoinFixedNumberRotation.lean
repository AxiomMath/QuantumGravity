import QG.Scalar.BlackHoles.Records.Memory.JoinMountedMean
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Multinomial

/-! Unitary changes of one-particle coordinates on fixed number sectors. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Recognition

variable {ι : Type} [Fintype ι]

/-- Occupations of total number exactly `N` on a finite one-particle list. -/
abbrev FixedNumberString (ι : Type) [Fintype ι] (N : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset ι) N)

private def fixedNumberWeight {N : ℕ} (a : FixedNumberString ι N) : ℂ :=
  (Real.sqrt (Nat.multinomial Finset.univ a.val) : ℂ)

/-- The symmetric tensor power of a repeated one-particle vector, in
normalized occupation coordinates. -/
def fixedNumberPower (N : ℕ) (z : (Register ι).E) : (Register (FixedNumberString ι N)).E :=
  WithLp.toLp 2 fun a => fixedNumberWeight a * ∏ j, z.ofLp j ^ a.val j

theorem fixedNumberPower_inner (N : ℕ) (z w : (Register ι).E) :
    ⟪fixedNumberPower N z, fixedNumberPower N w⟫_ℂ = ⟪z, w⟫_ℂ ^ N := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, fixedNumberPower, starRingEnd_apply]
  rw [Finset.sum_pow_eq_sum_piAntidiag
    (Finset.univ : Finset ι) (fun j => w.ofLp j * star (z.ofLp j)) N]
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : star (fixedNumberWeight a) = fixedNumberWeight a := Complex.conj_ofReal _
  have hw : fixedNumberWeight a * fixedNumberWeight a =
      (Nat.multinomial Finset.univ a.val : ℂ) := by
    unfold fixedNumberWeight
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  change (fixedNumberWeight a * ∏ j, w.ofLp j ^ a.val j) *
    star (fixedNumberWeight a * ∏ j, z.ofLp j ^ a.val j) = _
  rw [star_mul, hs, ← hw, star_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, star_pow]
  ring

private def occupationMonomial {N : ℕ} (a : FixedNumberString ι N) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a.val

private theorem occupationMonomial_injective {N : ℕ} :
    Function.Injective (occupationMonomial (ι := ι) (N := N)) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

theorem fixedNumberPower_total (N : ℕ) : Total (fixedNumberPower (ι := ι) N) := by
  apply (totalSpan _).mpr
  let S := Submodule.span ℂ (Set.range (fixedNumberPower (ι := ι) N))
  have hS : S = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    let g (a : FixedNumberString ι N) := star (v.ofLp a) * fixedNumberWeight a
    let P : MvPolynomial ι ℂ := ∑ a, MvPolynomial.monomial (occupationMonomial a) (g a)
    have he (z : ι → ℂ) : MvPolynomial.eval z P = ⟪v, fixedNumberPower N (WithLp.toLp 2 z)⟫_ℂ := by
      simp only [P, map_sum, MvPolynomial.eval_monomial, PiLp.inner_apply, RCLike.inner_apply,
        fixedNumberPower]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [occupationMonomial, Finsupp.equivFunOnFinite_symm_apply_apply, g, starRingEnd_apply]
      ring
    have hP : P = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [he, map_zero]
      exact (S.mem_orthogonal' v).mp hv _ (Submodule.subset_span ⟨_, rfl⟩)
    apply PiLp.ext
    intro a
    have hc : P.coeff (occupationMonomial a) = g a := by
      dsimp only [P]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, occupationMonomial_injective.eq_iff,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hP, AddMonoidAlgebra.coeff_zero] at hc
    have hw : fixedNumberWeight a ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))).ne'
    have hz : star (v.ofLp a) = 0 := (mul_eq_zero.mp hc.symm).resolve_right hw
    exact star_eq_zero.mp hz
  change Dense (S : Set (Register (FixedNumberString ι N)).E)
  rw [hS]
  exact dense_univ

/-- A one-particle unitary lifts to the genuine symmetric tensor power
on each fixed total-number sector. Its action on repeated tensors specifies
it uniquely because those tensors span. -/
theorem fixedNumberUnitary_exists (N : ℕ) (U : Unitary (Register ι) (Register ι)) :
    ∃ V : Unitary (Register (FixedNumberString ι N)) (Register (FixedNumberString ι N)),
      ∀ z, V (fixedNumberPower N z) = fixedNumberPower N (U z) := by
  let F := fixedNumberPower (ι := ι) N
  apply totalEquiv (v := F) (w := F ∘ U) (fixedNumberPower_total N)
  · apply (totalSpan _).mpr
    have hr : Set.range (F ∘ U) = Set.range F := by rw [Set.range_comp, U.surjective.range_eq, Set.image_univ]
    rw [hr]
    exact (totalSpan _).mp (fixedNumberPower_total N)
  · ext z w
    change ⟪fixedNumberPower N z, fixedNumberPower N w⟫_ℂ =
      ⟪fixedNumberPower N (U z), fixedNumberPower N (U w)⟫_ℂ
    rw [fixedNumberPower_inner, fixedNumberPower_inner, U.inner_map_map]

end QG.Scalar.Records
