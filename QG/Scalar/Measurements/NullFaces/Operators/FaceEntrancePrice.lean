import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence
import QG.Scalar.Integration.Operations.Admission

/-! The exact free spectral wait preserves the native entrance price. -/

noncomputable section
open Filter

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Canonical.Null QG.Witness QG.Scalar.Integration

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : QG.ScalarModel.Null.Harmonics} {positive : Bool}

private theorem face_wait_mean (σ : State x.H) (t : ℝ) :
    (inFrame (x.wait t) σ).mean x.D.energy = σ.mean x.D.energy := by
  have hLaw : stateLaw (inFrame (x.wait t) σ) x.D.energy = stateLaw σ x.D.energy := by
    unfold stateLaw
    congr 1
    funext n
    change x.D.energy.law (x.wait t (σ.vec n)) = x.D.energy.law (σ.vec n)
    rw [show x.wait t (σ.vec n) =
      QG.Oscillator.waitUnitary c.hbar x.D.energy t (σ.vec n) from by
        rw [QG.Oscillator.waitUnitary_apply]
        exact x.D.wait t _, spectral_wait_law]
  rw [trueMean, trueMean, hLaw]

/-- Price the physical input after the entrance displacement once.
The same full marginal and the same vacuum blank have their original
energy at every mark in either time direction. -/
theorem faceEnergyBounds_of_entrance (w : Field x) (J : Inverse H D positive C)
    (W : ℝ) (K : Set ℝ) (B : ℝ)
    (h : ∀ᶠ L in atTop,
      let U := pullOp (QG.ScalarModel.Null.entrance w z L)
      (∀ ρ ∈ Promise w J L W, ∃ σ, Reduced U ρ σ ∧
        MeanBound σ x.D.energy (B * (L + c.hbar * W / (L*b)))) ∧
      (positive → ∃ σ, VacuumRestriction x U σ ∧ L/B ≤ stateMean σ x.D.energy)) :
    FaceEnergyBounds w J W K B := by
  filter_upwards [h] with L hL t _
  let U := pullOp (QG.ScalarModel.Null.entrance w z L)
  let T := x.wait (L*t)
  constructor
  · intro ρ hρ
    obtain ⟨σ, hσ, hmean⟩ := hL.1 ρ hρ
    refine ⟨inFrame T σ, fun A => ?_, ?_⟩
    · rw [pushed T σ, hσ, faceFlight_pull]
      rfl
    · simpa only [T, MeanBound, face_wait_mean] using hmean
  · intro hp
    obtain ⟨σ, hσ, hmean⟩ := hL.2 hp
    refine ⟨inFrame T σ, fun A => ?_, ?_⟩
    · rw [pushed T σ, hσ, faceFlight_pull]
      rfl
    · simpa only [T, stateMean, face_wait_mean] using hmean

end QG.Scalar.Laboratory
