import QG.ScalarModel.BlackHoles.Incident

/-! Physical incident ports and the projection onto annulus-empty field states. -/

noncomputable section
namespace QG.Canonical.BH
open QG.ScalarModel QG.ScalarModel.BH

variable {c : Constants} {x : Realized c} {e : ℝ} {X : Space3}

/-- The unused port represents the corner cut out by the annulus-empty projection. -/
structure UnusedCorner (U : FourCurrents x e X) (E : Op x.H) : Prop where
  selfAdjoint : IsSelfAdjoint E
  idempotent : E * E = E
  fixed : ∀ v, E v = v ↔ annulusEmpty x e v
  compress : ∀ A, U.unused.pull A = U.unused.pull (E * A * E)
  map_mul : ∀ A B, U.unused.pull (A * E * B) = U.unused.pull A * U.unused.pull B
  map_adjoint : ∀ A, U.unused.pull A.adjoint = (U.unused.pull A).adjoint

def physicalPorts (U : FourCurrents x e X) : Prop :=
  Function.Surjective U.analyse ∧
  (∀ j, (∀ A B, (U.output j).pull (A * B) = (U.output j).pull A * (U.output j).pull B) ∧
    (∀ A, (U.output j).pull A.adjoint = ((U.output j).pull A).adjoint)) ∧
  ∃ E : Op x.H, UnusedCorner U E

theorem unusedPull_unit {U : FourCurrents x e X} {E : Op x.H} (hE : UnusedCorner U E) :
    U.unused.pull E = 1 := by
  calc
    U.unused.pull E = U.unused.pull (E * 1 * E) := by rw [mul_one, hE.idempotent]
    _ = U.unused.pull 1 := (hE.compress 1).symm
    _ = 1 := U.unused.total

theorem unusedPull_projection {U : FourCurrents x e X} {E A : Op x.H} (hE : UnusedCorner U E)
    (hA : IsSelfAdjoint A) (hidem : A * E * A = A) :
    IsSelfAdjoint (U.unused.pull A) ∧ U.unused.pull A * U.unused.pull A = U.unused.pull A := by
  constructor
  · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, ← hE.map_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]
  · rw [← hE.map_mul, hidem]

theorem unusedPull_zero_of_corner_zero {U : FourCurrents x e X} {E A : Op x.H}
    (hE : UnusedCorner U E) (hz : E * A * E = 0) : U.unused.pull A = 0 := by
  rw [hE.compress A, hz, map_zero]

theorem portOperator_ext {U : FourCurrents x e X} (hU : physicalPorts U)
    {A B : Op U.ports} (h : ∀ v, A (U.analyse v) = B (U.analyse v)) : A = B := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨v, rfl⟩ := hU.1 y
  exact h v

end QG.Canonical.BH
