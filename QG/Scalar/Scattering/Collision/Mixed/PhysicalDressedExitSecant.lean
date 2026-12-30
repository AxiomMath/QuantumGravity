import QG.Scalar.Scattering.Collision.Mixed.BoundedSignedDuhamelDerivative
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalDressedColumnWeight

/-! Secants of the exact signed pair exponential applied to weighted exits. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private local instance dressedSecantNormedAlgebraReal :
    NormedAlgebra ℝ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

private local instance dressedSecantContinuousSMulReal :
    ContinuousSMul ℝ (H →L[ℂ] H) :=
  ⟨show Continuous (fun p : ℝ × (H →L[ℂ] H) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private def pairDressing (K : H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  exp (s • (Complex.I • K))

/-- For the exact pair exponential, the exit secant has one cost from the
bare exit and one cost from changing the self-adjoint angular generator.
This inequality is uniform over every occupation cut of the bare exit. -/
theorem norm_pairDressedExit_slope_le
    (K : ℝ → H →L[ℂ] H) (hK : ∀ x, IsSelfAdjoint (K x))
    (g : ℝ → H) (s x y : ℝ) :
    ‖slope (fun z => pairDressing (K z) s (g z)) x y‖ ≤
      ‖slope g x y‖ + |s| * ‖slope K x y‖ * ‖g x‖ := by
  rw [slope_def_module, slope_def_module, slope_def_module, norm_smul, norm_smul, norm_smul]
  let U := pairDressing (K y) s
  let V := pairDressing (K x) s
  have hsub : U (g y) - V (g x) = U (g y - g x) + (U-V) (g x) := by
    simp only [map_sub, _root_.sub_apply]
    abel
  have hnorm : ‖U-V‖ ≤ |s| * ‖K y-K x‖ := by
    simpa only [U, V, pairDressing, sub_self, norm_zero, zero_mul, add_zero] using
      norm_exp_imag_selfAdjoint_sub_le (K y) (K x) (hK y) (hK x) s
  have h : ‖U (g y) - V (g x)‖ ≤ ‖g y-g x‖ + |s| * ‖K y-K x‖ * ‖g x‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add
      (le_of_eq (norm_exp_imag_selfAdjoint_apply (K y) (hK y) s (g y-g x)))
      (((U-V).le_opNorm (g x)).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))))
  change ‖(y-x)⁻¹‖ * ‖U (g y) - V (g x)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  ring

/-- The oriented pair Duhamel insertion differentiates the dressed
column, including the separate derivative of the bare exit. -/
theorem hasDerivAt_pairDressedExit
    (K : ℝ → H →L[ℂ] H) (g : ℝ → H) (s x : ℝ)
    {J : H →L[ℂ] H} {v : H}
    (hK : HasDerivAt (fun y => Complex.I • K y) J x)
    (hg : HasDerivAt g v x) :
    HasDerivAt (fun y => pairDressing (K y) s (g y))
      ((∫ r in 0..s, pairDressing (K x) (s-r) * J * pairDressing (K x) r) (g x) +
        pairDressing (K x) s v) x := by
  let U (y : ℝ) := pairDressing (K y) s
  let D := ∫ r in 0..s, pairDressing (K x) (s-r) * J * pairDressing (K x) r
  have hU : HasDerivAt U D x := hasDerivAt_bounded_signed_duhamel hK s
  let R := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  have hR : HasDerivAt (fun y => R (U y)) (R D) x :=
    R.hasFDerivAt.comp_hasDerivAt x hU
  exact hR.clm_apply hg

open ScalarModel
open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private trialMixedRestColumnOperator_selfAdjoint
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds

/-- This is the preceding secant on the actual physical pair generator,
with exactly the outgoing-space decoder used by the crossing formula. -/
theorem norm_fixedTotalDressedPhysicalExit_slope_le
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hprofile : ContinuousOn profile (Ioi 0)) (P : ℝ → futureCone)
    (g : ℝ → ExitColumn) (s x y : ℝ) :
    let K (z : ℝ) :=
      (trialMixedRestFibreKernel A c profile hprofile (P z)).columnOperator
        (H := RestHilbert.E) angularPhase
    ‖slope (fun z => pairDressing (K z) s (g z)) x y‖ ≤
      ‖slope g x y‖ + |s| * ‖slope K x y‖ * ‖g x‖ := by
  intro K
  exact norm_pairDressedExit_slope_le K
    (fun z => trialMixedRestColumnOperator_selfAdjoint A c profile hprofile (P z)) g s x y

/-- The secant on the two actual measured endpoint columns, with the
undressed physical exit at the same two totals. -/
theorem norm_slope_fixedTotalDressedPhysicalMixedColumn_le
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hprofile : ContinuousOn profile (Ioi 0)) (P : ℝ → futureCone) (s x y : ℝ) :
    let K (z : ℝ) := (trialMixedRestFibreKernel A c profile hprofile (P z)).columnOperator
      (H := RestHilbert.E) angularPhase
    let g (z : ℝ) := fixedTotalPhysicalMixedColumnLp A c (P z)
    ‖slope (fun z => fixedTotalDressedPhysicalMixedColumn A c profile hprofile (P z) s) x y‖ ≤
      ‖slope g x y‖ + |s| * ‖slope K x y‖ * ‖g x‖ := by
  intro K g
  exact norm_fixedTotalDressedPhysicalExit_slope_le A c profile hprofile P g s x y

end QG.Scalar.Scattering
