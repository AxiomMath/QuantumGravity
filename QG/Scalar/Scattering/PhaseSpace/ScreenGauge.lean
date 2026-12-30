import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import QG.Scalar.Scattering.Trees.Vertices.Reconstruct

/-! A covariant transverse mode has a unique spatial representative modulo
a transverse pure-gauge term. -/

noncomputable section
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel

def nullCovector (k : Four) (i : Index) : ℂ :=
  minkowski k (unit4 i)

@[simp] theorem nullCovector_zero (k : Four) : nullCovector k 0 = -(k.1 : ℂ) := by
  simp [nullCovector, minkowski, unit4]

@[simp] theorem nullCovector_succ (k : Four) (i : Axis) :
    nullCovector k i.succ = (k.2 i : ℂ) := by
  change (minkowski k (0, axis i) : ℂ) = _
  simp [minkowski, axis, EuclideanSpace.inner_single_right]

private theorem signed_nullCovector (k : Four) (i : Index) :
    (if i = 0 then (-1 : ℂ) else 1) * nullCovector k i = (at4 k i : ℂ) := by
  refine Fin.cases (by simp [at4]) (fun a => ?_) i
  simp [at4]

theorem contract_nullCovector (k : Four) :
    (∑ i : Index, (at4 k i : ℂ) * nullCovector k i) = (minkowski k k : ℂ) := by
  rw [Fin.sum_univ_succ]
  simp only [nullCovector_zero, nullCovector_succ, at4, Fin.cases_zero, Fin.cases_succ]
  rw [minkowski, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]
  simp only [pow_two, Complex.ofReal_mul]
  ring

/-- Covariant trace, transversality and symmetry of a tensor with real or
complex components. -/
def CovariantScreen (k : Four) (T : CTensor) : Prop :=
  (∀ i j, T i j = T j i) ∧
  (∑ i : Index, (if i = 0 then (-1 : ℂ) else 1) * T i i) = 0 ∧
  (∀ j, (∑ i : Index, (at4 k i : ℂ) * T i j) = 0)

def gaugeTensor (k : Four) (b : Index → ℂ) : CTensor :=
  Matrix.of fun i j => nullCovector k i * b j + b i * nullCovector k j

theorem gaugeTensor_covariantScreen (k : Four) (hk : minkowski k k = 0)
    (b : Index → ℂ) (hb : (∑ i : Index, (at4 k i : ℂ) * b i) = 0) :
    CovariantScreen k (gaugeTensor k b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [gaugeTensor, Matrix.of_apply]
    ring
  · simp only [gaugeTensor, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
      ← mul_assoc, signed_nullCovector, mul_comm (b _)]
    rw [hb]
    simp
  · intro j
    simp only [gaugeTensor, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
      ← mul_assoc, ← Finset.sum_mul, contract_nullCovector, hk,
      Complex.ofReal_zero, hb, zero_mul, add_zero]

/-- Gauge vector obtained by setting all time slots of the representative
to zero. Its transversality follows from the original tensor equation. -/
def timeGaugeVector (k : Four) (T : CTensor) (i : Index) : ℂ :=
  let a := T 0 0 / (2 * nullCovector k 0)
  (T 0 i - a * nullCovector k i) / nullCovector k 0

theorem timeGaugeVector_transverse (k : Four) (hnull : minkowski k k = 0)
    (T : CTensor) (hT : CovariantScreen k T) :
    (∑ i : Index, (at4 k i : ℂ) * timeGaugeVector k T i) = 0 := by
  simp only [timeGaugeVector, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
    Finset.sum_sub_distrib]
  have h (i : Index) : T 0 i = T i 0 := hT.1 _ _
  simp only [h, hT.2.2 0, mul_left_comm (at4 k _ : ℂ), ← Finset.mul_sum,
    contract_nullCovector, hnull, Complex.ofReal_zero, mul_zero, sub_zero, zero_div]

def spatialRepresentative (k : Four) (T : CTensor) : CTensor :=
  T - gaugeTensor k (timeGaugeVector k T)

theorem spatialRepresentative_zero_left (k : Four) (hk : k.1 ≠ 0) (T : CTensor) (i : Index) :
    spatialRepresentative k T 0 i = 0 := by
  have h : nullCovector k 0 ≠ 0 := by simp [hk]
  simp only [spatialRepresentative, Matrix.sub_apply, gaugeTensor, Matrix.of_apply, timeGaugeVector]
  field_simp [h]
  ring

theorem spatialRepresentative_covariantScreen (k : Four) (hnull : minkowski k k = 0)
    (T : CTensor) (hT : CovariantScreen k T) : CovariantScreen k (spatialRepresentative k T) := by
  have hg := gaugeTensor_covariantScreen k hnull _ (timeGaugeVector_transverse k hnull T hT)
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [spatialRepresentative, Matrix.sub_apply, hT.1 i j, hg.1 i j]
  · simp only [spatialRepresentative, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
      hT.2.1, hg.2.1, sub_zero]
  · intro j
    simp only [spatialRepresentative, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
      hT.2.2 j, hg.2.2 j, sub_zero]

theorem spatialRepresentative_screen (k : Four) (hk : k.1 ≠ 0) (hnull : minkowski k k = 0)
    (T : CTensor) (hT : CovariantScreen k T) :
    Screen k.2 (fun
      | .inl (i, j) => spatialRepresentative k T i.succ j.succ
      | .inr _ => 0) := by
  let S := spatialRepresentative k T
  have hS := spatialRepresentative_covariantScreen k hnull T hT
  refine ⟨fun i j => hS.1 i.succ j.succ, ?_, ?_⟩
  · have hh := hS.2.1
    rw [Fin.sum_univ_succ] at hh
    simpa only [S, tt, ite_true, spatialRepresentative_zero_left k hk, mul_zero, zero_add,
      Fin.succ_ne_zero, ite_false, one_mul] using hh
  · intro j
    have hh := hS.2.2 j.succ
    rw [Fin.sum_univ_succ] at hh
    simpa only [S, tt, spatialRepresentative_zero_left k hk, mul_zero, zero_add,
      at4, Fin.cases_succ] using hh

end QG.Scalar.Scattering
