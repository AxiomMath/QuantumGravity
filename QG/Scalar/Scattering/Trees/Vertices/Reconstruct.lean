import QG.Scalar.Scattering.Trees.Vertices.Projection

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

theorem reconstruct_tensor (k : Space3) (T : Mat3)
    (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0)
    (hp : ∀ j, ∑ i, k i * T i j = 0) :
    (∑ a : Component,
      (conj (traceWith (basisMode k a).1 (spatialPolarization T).1)) • basisMode k a) =
      spatialPolarization T := by
  have hleft (a j : Axis) : (∑ i, Project k a i * T i j) = T a j := by
    have term (i : Axis) : Project k a i * T i j =
        T i j * kr a i - (k i * T i j) * (k a / ‖k‖ ^ 2) := by
      simp only [Project, Matrix.of_apply]
      ring
    simp_rw [term, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mul_kr, hp j,
      zero_mul, sub_zero]
  have hright (i b : Axis) : (∑ j, Project k b j * T i j) = T i b := by
    calc
      _ = ∑ j, Project k b j * T j i :=
        Finset.sum_congr rfl fun j _ => by rw [hs i j]
      _ = _ := (hleft b i).trans (hs b i)
  have hdouble (a b : Axis) :
      (∑ i, ∑ j, Project k a i * Project k b j * T i j) = T a b := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hright, hleft]
  have hswapped (a b : Axis) :
      (∑ i, ∑ j, Project k a j * Project k b i * T i j) = T a b := by
    simp_rw [mul_comm (Project k a _) (Project k b _)]
    exact (hdouble b a).trans (hs b a)
  have htrace (a b : Axis) :
      (∑ i, ∑ j, Project k a b * Project k i j * T i j) = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hright, ht, mul_zero]
  have hcoeff (a b : Axis) : (∑ i, ∑ j, ttBasisCoeff k a b i j * T i j) = T a b := by
    simp_rw [ttBasisCoeff, div_mul_eq_mul_div, sub_mul, add_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hdouble, hswapped, htrace]
    ring
  have hsymm (a b i j : Axis) : ttBasisCoeff k a b i j = ttBasisCoeff k i j a b := by
    unfold ttBasisCoeff
    rw [project_symm k i a, project_symm k j b, project_symm k i b, project_symm k j a]
    ring
  have hweight (i j : Axis) :
      traceWith (basisMode k (tt i j)).1 (spatialPolarization T).1 = (T i j : ℂ) := by
    rw [traceWith_tensor]
    change (∑ a : Axis, ∑ b : Axis, (ttBasisCoeff k a b i j : ℂ) * (T a b : ℂ)) = _
    simp_rw [hsymm _ _ i j, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hcoeff i j]
  have hscalar (u : Unit) :
      conj (traceWith (basisMode k (.inr u)).1 (spatialPolarization T).1) •
        basisMode k (.inr u) = 0 := by
    simp [basisMode, scalarMode, traceWith]
  rw [Fintype.sum_sum_type]
  simp only [hscalar, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  change (∑ i : Axis, ∑ j : Axis,
    conj (traceWith (basisMode k (tt i j)).1 (spatialPolarization T).1) •
      basisMode k (tt i j)) = _
  have hbasis (i j : Axis) :
      basisMode k (tt i j) = spatialPolarization (TTproject k (symmetricBasis i j)) := rfl
  simp_rw [hweight, Complex.conj_ofReal, hbasis]
  refine Prod.ext ?_ ?_
  · apply Matrix.ext
    intro a b
    simp only [Prod.fst_sum, Matrix.sum_apply]
    change (∑ i : Axis, ∑ j : Axis, (T i j : ℂ) *
      (spatialPolarization (TTproject k (symmetricBasis i j))).1 a b) =
        (spatialPolarization T).1 a b
    induction a using Fin.cases with
    | zero =>
      simp [spatialPolarization]
    | succ a =>
      induction b using Fin.cases with
      | zero =>
        simp [spatialPolarization]
      | succ b =>
        simp only [spatialPolarization, Matrix.of_apply, Fin.cases_succ, ttBasis_apply]
        simp_rw [mul_comm (T _ _ : ℂ), ← Complex.ofReal_mul, ← Complex.ofReal_sum, hcoeff]
  · simp only [Prod.snd_sum]
    change (∑ i : Axis, ∑ j : Axis, (T i j : ℂ) * 0) = 0
    simp

end QG.Scalar.Scattering
