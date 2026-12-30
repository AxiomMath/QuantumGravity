import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelAverage

/-! Fourier extraction of every exact occupation column in an arbitrary
regular one-mode Weyl action. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator Recognition Scalar.Fields

set_option autoImplicit false

/-- The same phase-space path and coefficients work in each Weyl action
and for every vector of its untouched multiplicity space. -/
theorem levelColumn_integral {H K : Hilbert} (A : PlaneAction H (1 + 0))
    (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (ht : Total (ket one_pos B J))
    (n : ℕ) (v : A.spectator.E) :
    (∫ t in Icc (0 : ℝ) (2 * Real.pi),
      levelCoeff n t • A.W (levelPath B n t) (A.includeGround v)) =
      (A.columns B J ht).V (fun _ => n) v := by
  have hInt : IntegrableOn (fun t => levelCoeff n t • ket one_pos B J (levelLabel B n t))
      (Icc (0 : ℝ) (2 * Real.pi)) := (levelKet_continuous B J n).integrableOn_Icc
  rw [A.column_apply, ← levelKet_integral B J n, ← (A.copy B J v).integral_comp_comm hInt]
  simp_rw [map_smul, A.copy_ket B J ht, PlaneAction.orbit, ← levelPath_eq_point]

end QG.Scalar.Measurements.Laboratory
