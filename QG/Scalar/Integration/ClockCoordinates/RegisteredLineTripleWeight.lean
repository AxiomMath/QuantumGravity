import QG.Scalar.Fields.Occupation.TripleShell
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

/-! The triple operators agree on spin components joined by a nonzero rotation weight. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH QG.Scalar.Binding
open private RowRotation.spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

set_option autoImplicit false

/-- A nonzero spin weight preserves the scalar slots that decide which
ordered triples contribute to the operator. -/
theorem lineTripleOp_eq_of_weight {n : ℕ} (c : Constants) (μ : Measure Mat3)
    [IsProbabilityMeasure μ] (j : ℕ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (σ τ : Spins n)
    (hw : BindingSourceRotation.spinWeight R σ τ ≠ 0) :
    Fields.guardTriplesOp n c μ j σ = Fields.guardTriplesOp n c μ j τ := by
  have hScalar (i : Fin n) : σ i = sc ↔ τ i = sc :=
    RowRotation.spinWeight_scalar_iff R hw i
  apply ContinuousLinearMap.ext
  intro f
  let v : Sector n := fun k _ => f k
  have hAverage (Q : Mat3) (a : Fin 3 ↪ Fin n) (k : Shell n) :
      Guard.average c j Q v a k σ = Guard.average c j Q v a k τ := by
    have hActive : (∀ i : Fin 3, σ (a i) = sc) ↔ ∀ i : Fin 3, τ (a i) = sc :=
      forall_congr' fun i => hScalar (a i)
    classical
    simp only [Guard.average, v]
    exact if_congr (and_congr hActive Iff.rfl) rfl rfl
  have hTriples (k : Shell n) : Guard.triples c μ j v k σ = Guard.triples c μ j v k τ := by
    simp only [Guard.triples, hAverage]
  have hσ := Fields.guardTriplesOp_apply_toLp_ae c μ j σ v (Lp.memLp f)
  have hτ := Fields.guardTriplesOp_apply_toLp_ae c μ j τ v (Lp.memLp f)
  rw [Lp.toLp_coeFn] at hσ hτ
  apply Lp.ext
  filter_upwards [hσ, hτ] with k hkσ hkτ
  exact hkσ.trans ((hTriples k).trans hkτ.symm)

end QG.Scalar.Integration.RegisteredClockBlocks
