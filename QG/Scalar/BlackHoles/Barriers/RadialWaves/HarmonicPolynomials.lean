import QG.ScalarModel.NullProfiles
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Real homogeneous harmonic polynomials in the three Cartesian coordinates. -/

noncomputable section

open MvPolynomial
open QG.ScalarModel
open scoped BigOperators

namespace QG.Scalar.Barriers

abbrev CartesianPolynomial := MvPolynomial (Fin 3) ℝ

abbrev HomogeneousPolynomial (l : ℕ) := ↥(homogeneousSubmodule (Fin 3) ℝ l)

/-- The formal Laplacian on Cartesian polynomials. -/
def polynomialLaplacian : CartesianPolynomial →ₗ[ℝ] CartesianPolynomial :=
  ∑ i : Fin 3, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

theorem polynomialLaplacian_apply (P : CartesianPolynomial) :
    polynomialLaplacian P = ∑ i : Fin 3, pderiv i (pderiv i P) := by
  simp [polynomialLaplacian, LinearMap.sum_apply]

/-- The Laplacian lowers homogeneous degree by two. -/
def homogeneousLaplacian (l : ℕ) :
    HomogeneousPolynomial l →ₗ[ℝ] HomogeneousPolynomial (l - 2) :=
  (polynomialLaplacian.comp (homogeneousSubmodule (Fin 3) ℝ l).subtype).codRestrict _ (by
    intro P
    have hP : (P : CartesianPolynomial).IsHomogeneous l := P.property
    change (polynomialLaplacian (P : CartesianPolynomial)).IsHomogeneous (l - 2)
    rw [polynomialLaplacian_apply]
    apply IsHomogeneous.sum
    intro i _
    exact (hP.pderiv (i := i)).pderiv (i := i))

/-- The space of homogeneous harmonic polynomials of degree `l`. -/
abbrev HarmonicPolynomial (l : ℕ) := ↥(homogeneousLaplacian l).ker

instance (l : ℕ) : Module.Finite ℝ (HomogeneousPolynomial l) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)

theorem finrank_homogeneousPolynomial (l : ℕ) :
    Module.finrank ℝ (HomogeneousPolynomial l) = (l + 2).choose 2 := by
  let exponents : Set (Fin 3 →₀ ℕ) := {d | d.degree = l}
  let e : Sym (Fin 3) l ≃ exponents := Sym.equivNatSum _ _
  let : Fintype exponents := Fintype.ofEquiv _ e
  unfold HomogeneousPolynomial
  rw [homogeneousSubmodule_eq_finsupp_supported, (AddMonoidAlgebra.supportedEquivFinsupp
    (R := ℝ) (S := ℝ) exponents).finrank_eq]
  rw [Module.finrank_finsupp_self (R := ℝ) (ι := exponents), ← Fintype.card_congr e,
    Sym.card_sym_eq_choose]
  have he : Fintype.card (Fin 3) + l - 1 = l + 2 := by simp; omega
  rw [he]
  exact Nat.choose_symm_of_eq_add (n := l + 2) (a := l) (b := 2) rfl

private theorem pderiv_eq_zero_of_degree_zero {P : CartesianPolynomial}
    (h : P.IsHomogeneous 0) (i : Axis) : pderiv i P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

theorem finrank_harmonicPolynomial_lower (l : ℕ) :
    2 * l + 1 ≤ Module.finrank ℝ (HarmonicPolynomial l) := by
  have hdim := (homogeneousLaplacian l).finrank_range_add_finrank_ker
  change Module.finrank ℝ (LinearMap.range (homogeneousLaplacian l)) +
    Module.finrank ℝ (HarmonicPolynomial l) = _ at hdim
  rw [finrank_homogeneousPolynomial] at hdim
  rcases l with _ | _ | l
  · have hz : homogeneousLaplacian 0 = 0 := by
      apply LinearMap.ext
      intro P
      apply Subtype.ext
      change polynomialLaplacian (P : CartesianPolynomial) = 0
      rw [polynomialLaplacian_apply]
      simp [pderiv_eq_zero_of_degree_zero P.property]
    rw [LinearMap.range_eq_bot.2 hz, finrank_bot, zero_add] at hdim
    exact hdim.ge
  · have hz : homogeneousLaplacian 1 = 0 := by
      apply LinearMap.ext
      intro P
      apply Subtype.ext
      change polynomialLaplacian (P : CartesianPolynomial) = 0
      rw [polynomialLaplacian_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact pderiv_eq_zero_of_degree_zero (P.property.pderiv) _
    rw [LinearMap.range_eq_bot.2 hz, finrank_bot, zero_add] at hdim
    exact hdim.ge
  · have hrange := Submodule.finrank_le (LinearMap.range (homogeneousLaplacian (l + 2)))
    rw [finrank_homogeneousPolynomial] at hrange
    simp only [Nat.add_sub_cancel] at hrange
    have hchoose : (l + 2 + 2).choose 2 = (l + 2).choose 2 + (l + 2) + (l + 3) := by
      calc
        (l + 2 + 2).choose 2 = (l + 3).choose 2 + (l + 3).choose 1 :=
          by simpa only [add_comm ((l + 3).choose 1) _] using Nat.choose_succ_succ (l + 3) 1
        _ = ((l + 2).choose 2 + (l + 2).choose 1) + (l + 3).choose 1 :=
          congrArg (· + (l + 3).choose 1)
            (by simpa only [add_comm ((l + 2).choose 1) _] using Nat.choose_succ_succ (l + 2) 1)
        _ = _ := by simp
    change Module.finrank ℝ (LinearMap.range (homogeneousLaplacian (l + 2))) +
      Module.finrank ℝ (HarmonicPolynomial (l + 2)) = (l + 2 + 2).choose 2 at hdim
    change 2 * (l + 2) + 1 ≤ Module.finrank ℝ (HarmonicPolynomial (l + 2))
    rw [hchoose] at hdim
    omega

/-- Evaluation at the Cartesian coordinates of a Euclidean point. -/
def polynomialFunction (P : CartesianPolynomial) : Function3 :=
  fun x => MvPolynomial.eval (fun i => x i) P

@[simp] theorem polynomialFunction_C (a : ℝ) :
    polynomialFunction (C a) = fun _ => a := by
  funext x
  exact MvPolynomial.eval_C _

@[simp] theorem polynomialFunction_add (P Q : CartesianPolynomial) :
    polynomialFunction (P + Q) = polynomialFunction P + polynomialFunction Q := by
  ext x
  exact map_add (MvPolynomial.eval _) P Q

@[simp] theorem polynomialFunction_zero :
    polynomialFunction 0 = 0 := by
  ext x
  exact map_zero (MvPolynomial.eval _)

@[simp] theorem polynomialFunction_smul (a : ℝ) (P : CartesianPolynomial) :
    polynomialFunction (a • P) = a • polynomialFunction P := by
  ext x
  exact MvPolynomial.smul_eval _ _ _

theorem polynomialFunction_injective : Function.Injective polynomialFunction := by
  intro P Q h
  exact MvPolynomial.funext fun x => congrFun h (WithLp.toLp 2 x)

theorem polynomialFunction_contDiff (P : CartesianPolynomial) (m : ℕ) :
    ContDiff ℝ m (polynomialFunction P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [polynomialFunction_C] using (contDiff_const :
      ContDiff ℝ m fun _ : Space3 => a)
  | add p q hp hq => rw [polynomialFunction_add]; exact hp.add hq
  | mul_X p i hp =>
      have hc : ContDiff ℝ m (fun x : Space3 => x i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      have he : polynomialFunction (p * MvPolynomial.X i) =
          fun x => polynomialFunction p x * x i := by
        funext x
        simp [polynomialFunction]
      rw [he]
      exact hp.mul hc

theorem partialD_polynomialFunction (P : CartesianPolynomial) (i : Axis) :
    partialD (polynomialFunction P) i = polynomialFunction (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      funext x
      simp [partialD, fderiv_const_apply]
  | add p q hp hq =>
      ext x
      have hP := (polynomialFunction_contDiff p 1).differentiable (by norm_num) x
      have hQ := (polynomialFunction_contDiff q 1).differentiable (by norm_num) x
      simp only [map_add, polynomialFunction_add, Pi.add_apply, ← hp, ← hq]
      rw [partialD, fderiv_add hP hQ]
      rfl
  | mul_X p j hp =>
      have hP := (polynomialFunction_contDiff p 1).differentiable (by norm_num)
      let coord : Space3 →L[ℝ] ℝ := EuclideanSpace.proj j
      have hEq : polynomialFunction (p * MvPolynomial.X j) = polynomialFunction p * coord := by
        ext x
        simp [polynomialFunction, coord]
      ext x
      rw [hEq, partialD, fderiv_mul (hP x) (coord.differentiableAt)]
      have hpx : fderiv ℝ (polynomialFunction p) x (axis i) =
          polynomialFunction (pderiv i p) x := congrFun hp x
      simp only [add_apply, smul_apply, ContinuousLinearMap.fderiv, hpx, pderiv_mul]
      by_cases h : i = j
      · subst j
        simp [polynomialFunction, coord, axis,
          mul_comm, add_comm]
      · have h' : j ≠ i := Ne.symm h
        simp [polynomialFunction, coord, axis, h', mul_comm]

theorem grad2_polynomialFunction (P : CartesianPolynomial) :
    grad2 (polynomialFunction P) = polynomialFunction (polynomialLaplacian P) := by
  ext x
  simp [grad2, partialD_polynomialFunction, polynomialLaplacian_apply,
    polynomialFunction, map_sum]

theorem polynomialFunction_homogeneous {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) (a : ℝ) (x : Space3) :
    polynomialFunction P (a • x) = a ^ l * polynomialFunction P x := by
  have eq : ∀ d ∈ P.support, (∏ i ∈ d.support, (a * x i) ^ d i) =
      a ^ l * ∏ i ∈ d.support, x i ^ d i := by
    intro d hd
    have hdg : d.degree = l := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp hd)
    rw [show l = ∑ i ∈ d.support, d i from hdg.symm, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
  unfold polynomialFunction
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  change P.coeff d * (∏ i ∈ d.support, (a * x i) ^ d i) = _
  rw [eq d hd]
  ring

theorem polynomialFunction_euler {P : CartesianPolynomial} {l : ℕ}
    (hP : P.IsHomogeneous l) (x : Space3) :
    (∑ i, x i * partialD (polynomialFunction P) i x) =
      (l : ℝ) * polynomialFunction P x := by
  have h := congrArg (MvPolynomial.eval (fun i => x i)) hP.sum_X_mul_pderiv
  simpa [map_sum, map_mul, eval_X, partialD_polynomialFunction, polynomialFunction,
    nsmul_eq_mul] using h

end QG.Scalar.Barriers
