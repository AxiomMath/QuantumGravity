import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter

/-! Exhausting the nonvacuum projection of a countable unused family. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration

variable {H : Hilbert}

/-- The unused occupation projections for successive finite prefixes.
The ranges are nested since a particle in a prefix is also in every
larger prefix. -/
structure FaceModeExhaustion (H : Hilbert) where
  finiteOccupation : ℕ → Op H
  finiteProjection : ∀ n, IsStarProjection (finiteOccupation n)
  nested : Monotone (fun n => (finiteOccupation n).range)

def FaceModeExhaustion.wholeOccupation (A : FaceModeExhaustion H) : Op H :=
  (⨆ n, (A.finiteOccupation n).range).topologicalClosure.starProjection

theorem FaceModeExhaustion.wholeProjection (A : FaceModeExhaustion H) :
    IsStarProjection A.wholeOccupation := isStarProjection_starProjection

theorem FaceModeExhaustion.strong (A : FaceModeExhaustion H) (v : H.E) :
    Tendsto (fun n => A.finiteOccupation n v) atTop (𝓝 (A.wholeOccupation v)) := by
  let U (n : ℕ) := (A.finiteOccupation n).range
  let hRange (n : ℕ) := isStarProjection_iff_eq_starProjection_range.mp (A.finiteProjection n)
  let : ∀ n : ℕ, (U n).HasOrthogonalProjection := fun n => (hRange n).choose
  have hEq (n : ℕ) : A.finiteOccupation n = (U n).starProjection := (hRange n).choose_spec
  change Tendsto (fun n => A.finiteOccupation n v) atTop
    (𝓝 ((⨆ n, U n).topologicalClosure.starProjection v))
  exact (Submodule.starProjection_tendsto_closure_iSup U A.nested v).congr
    (fun n => DFunLike.congr_fun (hEq n).symm v)

theorem faceModeProjection_read (ρ : State H) (A : Op H) (hA : IsStarProjection A) :
    promisedStockEnergy ρ A = (ρ.read A).re := by
  rw [promisedStockEnergy_eq_read, hA.isSelfAdjoint.adjoint_eq]
  change (ρ.read (A * A)).re = _
  rw [hA.isIdempotentElem.eq]

/-- The same state bound survives exhaustion of the finite unused families. -/
theorem FaceModeExhaustion.read_le (A : FaceModeExhaustion H) (ρ : State H) {ε : ℝ}
    (h : ∀ n, (ρ.read (A.finiteOccupation n)).re ≤ ε) :
    promisedStockEnergy ρ A.wholeOccupation ≤ ε := by
  let v := faceDensityVector ρ
  have hMass (P : Op H) :
      promisedStockEnergy ρ P = ‖amplify ℕ P v‖ ^ 2 :=
    (idleSquare (amplify ℕ P v)).tsum_eq
  have hT : Tendsto (fun n => ‖amplify ℕ (A.finiteOccupation n) v‖ ^ 2) atTop
      (𝓝 (‖amplify ℕ A.wholeOccupation v‖ ^ 2)) :=
    ((amplifyLimits (fun n => (A.finiteProjection n).norm_le _) A.strong v).norm).pow 2
  rw [hMass]
  apply le_of_tendsto hT
  exact Eventually.of_forall fun n => (hMass _).symm.trans_le
    ((faceModeProjection_read ρ _ (A.finiteProjection n)).trans_le (h n))

end QG.Scalar.Laboratory
