import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedCount
import QG.Scalar.Fields.Returns.Gap.RareReturnGapRotationRemainder

/-! The signs and occupation components of the registered Stone columns. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

/-- The projection onto particle number \(n\) in the original symmetric
screened Fock carrier. -/
def rareReturn_orderedOccupation (S : Sectors H) (n : ℕ) : Op H :=
  (ShellObservable.number.spectral S).P {(n : ℝ)}

private theorem orderedOccupation_adjoint (S : Sectors H) (n : ℕ) :
    (rareReturn_orderedOccupation S n).adjoint = rareReturn_orderedOccupation S n :=
  ((ShellObservable.number.spectral S).symm _ (measurableSet_singleton _)).adjoint_eq

private theorem orderedOccupation_idempotent (S : Sectors H) (n : ℕ) (u : H.E) :
    rareReturn_orderedOccupation S n (rareReturn_orderedOccupation S n u) =
      rareReturn_orderedOccupation S n u := by
  have h := ((ShellObservable.number.spectral S).inter {(n : ℝ)} {(n : ℝ)}
    (measurableSet_singleton _) (measurableSet_singleton _)).symm
  rw [inter_self] at h
  exact DFunLike.congr_fun h u

private theorem orderedOccupation_orthogonal (S : Sectors H) {n m : ℕ} (hne : n ≠ m) (u : H.E) :
    rareReturn_orderedOccupation S n (rareReturn_orderedOccupation S m u) = 0 := by
  have h := ((ShellObservable.number.spectral S).inter {(n : ℝ)} {(m : ℝ)}
    (measurableSet_singleton _) (measurableSet_singleton _)).symm
  rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (by exact_mod_cast hne))] at h
  have hz := (ShellObservable.number.spectral S).mass u (∅ : Set ℝ) MeasurableSet.empty
  rw [measureReal_empty] at hz
  exact (DFunLike.congr_fun h u).trans (norm_eq_zero.mp (by nlinarith [hz]))

/-- Upward Wick block after projecting to its source and target
occupations. The argument is the physical shell-summed Wick map. -/
def rareReturn_orderedRaise (S : Sectors H) (n : ℕ) (B : Op H) : Op H :=
  (rareReturn_orderedOccupation S (n+1)) * B * (rareReturn_orderedOccupation S n)

private theorem orderedRaise_apply (S : Sectors H) (n : ℕ) (B : Op H) (u : H.E) :
    rareReturn_orderedRaise S n B u =
      rareReturn_orderedOccupation S (n+1) (B (rareReturn_orderedOccupation S n u)) := rfl

private theorem orderedRaise_adjoint_apply (S : Sectors H) (n : ℕ) (B : Op H) (u : H.E) :
    (rareReturn_orderedRaise S n B).adjoint u =
      rareReturn_orderedOccupation S n (B.adjoint (rareReturn_orderedOccupation S (n+1) u)) := by
  unfold rareReturn_orderedRaise
  change (star (rareReturn_orderedOccupation S (n+1) * B * rareReturn_orderedOccupation S n)) u = _
  simp only [star_mul, ContinuousLinearMap.star_eq_adjoint, orderedOccupation_adjoint]
  rfl

private theorem orderedOccupation_of_fixed (S : Sectors H) {n m : ℕ} {u : H.E}
    (hu : rareReturn_orderedOccupation S n u = u) (hne : m ≠ n) :
    rareReturn_orderedOccupation S m u = 0 := by
  nth_rw 1 [← hu]
  exact orderedOccupation_orthogonal S hne u

/-- Signed Stone action on the first two occupations. The opening
coefficient already includes the phase (i A_c) for the upward block. -/
def rareReturn_orderedLowAction (S : Sectors H) (oneTwo twoThree : Op H) : Op H :=
  (-Complex.I) • (rareReturn_orderedRaise S 1 oneTwo + rareReturn_orderedRaise S 2 twoThree) +
    Complex.I • ((rareReturn_orderedRaise S 1 oneTwo).adjoint +
      (rareReturn_orderedRaise S 2 twoThree).adjoint)

theorem rareReturn_ordered_first_single (S : Sectors H) (oneTwo twoThree : Op H)
    {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a) :
    rareReturn_orderedLowAction S oneTwo twoThree a =
      -Complex.I • rareReturn_orderedRaise S 1 oneTwo a := by
  have h₂ := orderedOccupation_of_fixed S ha (by decide : (2 : ℕ) ≠ 1)
  have h₃ := orderedOccupation_of_fixed S ha (by decide : (3 : ℕ) ≠ 1)
  change (-Complex.I) • (rareReturn_orderedRaise S 1 oneTwo a +
    rareReturn_orderedRaise S 2 twoThree a) +
    Complex.I • ((rareReturn_orderedRaise S 1 oneTwo).adjoint a +
      (rareReturn_orderedRaise S 2 twoThree).adjoint a) = _
  simp [orderedRaise_apply, orderedRaise_adjoint_apply, h₂, h₃]

theorem rareReturn_ordered_first_pair (S : Sectors H) (oneTwo twoThree : Op H)
    {b : H.E} (hb : rareReturn_orderedOccupation S 2 b = b) :
    rareReturn_orderedLowAction S oneTwo twoThree b =
      Complex.I • ((rareReturn_orderedRaise S 1 oneTwo).adjoint b -
        rareReturn_orderedRaise S 2 twoThree b) := by
  have h₁ := orderedOccupation_of_fixed S hb (by decide : (1 : ℕ) ≠ 2)
  have h₃ := orderedOccupation_of_fixed S hb (by decide : (3 : ℕ) ≠ 2)
  change (-Complex.I) • (rareReturn_orderedRaise S 1 oneTwo b +
    rareReturn_orderedRaise S 2 twoThree b) +
    Complex.I • ((rareReturn_orderedRaise S 1 oneTwo).adjoint b +
      (rareReturn_orderedRaise S 2 twoThree).adjoint b) = _
  simp [orderedRaise_apply, orderedRaise_adjoint_apply, h₁, h₃, sub_eq_add_neg, add_comm]

/-- For each of the three ordered colour pairs, the scalar return enters
the unweighted second column with a plus sign and the three-particle
Wick term with a minus sign. -/
theorem rareReturn_ordered_second_single (S : Sectors H)
    (oneTwo₀ twoThree₀ oneTwo₁ twoThree₁ : Op H)
    {a : H.E} (ha : rareReturn_orderedOccupation S 1 a = a) :
    rareReturn_orderedLowAction S oneTwo₁ twoThree₁
        (rareReturn_orderedLowAction S oneTwo₀ twoThree₀ a) =
      let v := rareReturn_orderedRaise S 1 oneTwo₀ a
      (rareReturn_orderedRaise S 1 oneTwo₁).adjoint v - rareReturn_orderedRaise S 2 twoThree₁ v := by
  let v := rareReturn_orderedRaise S 1 oneTwo₀ a
  have hv : rareReturn_orderedOccupation S 2 v = v := by
    change rareReturn_orderedOccupation S 2
        (rareReturn_orderedOccupation S 2 (oneTwo₀ (rareReturn_orderedOccupation S 1 a))) = _
    exact orderedOccupation_idempotent S 2 _
  rw [rareReturn_ordered_first_single S _ _ ha]
  change rareReturn_orderedLowAction S oneTwo₁ twoThree₁ (-Complex.I • v) = _
  rw [map_smul, rareReturn_ordered_first_pair S _ _ hv, smul_smul, neg_mul, ← pow_two, Complex.I_sq, neg_neg,
    one_smul]

end QG.Scalar.Fields
