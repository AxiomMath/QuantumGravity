import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelProduct

/-! The products of coherent-circle rises and Gaussian projections
yield the exact occupation matrix units. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Oscillator Recognition Fields Canonical.InstalledSupply

variable {H : Hilbert} {ι : Type}

/-- The vacuum is between the rise to a and the adjoint of the rise to b. -/
def levelMatrixUnit (A : ι → PlaneAction H (1 + 0)) (B : Resolution 1 0) (axes : List ι)
    (a b : ι → ℕ) : Op H :=
  levelRiseProduct A B axes a * levelVacuumProduct A axes * (levelRiseProduct A B axes b).adjoint

/-- Both products act on the original columns with their original
multiplicity, so the resulting operator is the corresponding matrix unit. -/
theorem levelMatrixUnit_eq {c : Constants} {x : Realized c} {K : Hilbert}
    (D : Columns x.H (ι → ℕ)) (A : ι → PlaneAction x.H (1 + 0)) (B : Resolution 1 0)
    (U : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B U))
    {Q P : ι → Spectrum x.H}
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (P i) i)
    (hQ : ∀ i, Stone (Q i) fun t => (A i).W (PlaneAction.point B (t • axisKick B 0)))
    (hP : ∀ i, Stone (P i) fun t => (A i).W (PlaneAction.point B (t • phaseTurn (axisKick B 0))))
    (axes : List ι) (hAxes : axes.Nodup) (hCover : ∀ i, i ∈ axes) (a b : ι → ℕ) :
    levelMatrixUnit A B axes a b =
      (D.V a).toContinuousLinearMap.comp (D.V b).toContinuousLinearMap.adjoint := by
  have hColumn (k : ι → ℕ) :
      (levelRiseProduct A B axes k).comp (D.V 0).toContinuousLinearMap =
        (D.V k).toContinuousLinearMap :=
    ContinuousLinearMap.ext (levelRiseProduct_apply_zero D A B U ht hD hQ hP axes hAxes hCover k)
  rw [levelMatrixUnit, levelVacuumProduct_eq D A B U ht hD hQ hP axes hCover, ← hColumn a, ← hColumn b,
    ContinuousLinearMap.adjoint_comp]
  ext v
  rfl

end QG.Scalar.Measurements.Laboratory
