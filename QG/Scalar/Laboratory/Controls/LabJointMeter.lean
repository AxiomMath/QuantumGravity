import QG.ScalarModel.Realization
import QG.Recognition.Transport
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! A unitary commuting with the coordinate events of the joint meter
commutes with its bounded Borel calculus. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition

variable {H : Hilbert}

/-- A unitary preserving all scalar spectral laws commutes with the
bounded Borel operators of the same spectral resolution. -/
theorem labSpectral_commutes_of_laws {X : Type} [MeasurableSpace X]
    (S : Spectral H X) (U : Unitary H H) (h : ∀ v, S.law (U v) = S.law v)
    {f : X → ℂ} (hf : IsBoundedBorel f) : Commute (unitaryOp U) (S.bounded f) := by
  have hEq : carry U.symm (S.bounded f) = S.bounded f := by
    apply operatorDiag
    intro v
    rw [carryApply, LinearIsometryEquiv.symm_symm,
      ← U.inner_map_map v (U.symm (S.bounded f (U v))), U.apply_symm_apply,
      boundedDiag S hf, boundedDiag S hf, h]
  apply ContinuousLinearMap.ext
  intro v
  change U (S.bounded f v) = S.bounded f (U v)
  have hv := DFunLike.congr_fun hEq v
  rw [carryApply, LinearIsometryEquiv.symm_symm] at hv
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (congrArg U hv).symm

/-- Finite intersections of coordinate events generate the joint meter's
sigma algebra. Commuting with every coordinate event preserves every joint
vector law, and hence every bounded Borel function of the original meter. -/
theorem labJointMeter_commutes {κ : Type} (S : Spectral H (κ → ℝ)) (U : Unitary H H)
    (hU : ∀ i s, MeasurableSet s → Commute (unitaryOp U) (S.P {y | y i ∈ s}))
    {f : (κ → ℝ) → ℂ} (hf : IsBoundedBorel f) : Commute (unitaryOp U) (S.bounded f) := by
  let C : Set (Set (κ → ℝ)) := {t | ∃ (i : κ) (s : Set ℝ), MeasurableSet s ∧ (fun y => y i) ⁻¹' s = t}
  have hGen : (inferInstance : MeasurableSpace (κ → ℝ)) =
      MeasurableSpace.generateFrom (generatePiSystem C) := by
    rw [generateFrom_generatePiSystem_eq]
    exact MeasurableSpace.pi_eq_generateFrom_projections
  have hEvent (s : Set (κ → ℝ)) (hs : s ∈ generatePiSystem C) :
      MeasurableSet s ∧ Commute (unitaryOp U) (S.P s) := by
    induction hs using generatePiSystem_induction with
    | base s hs =>
      obtain ⟨i, t, ht, rfl⟩ := hs
      exact ⟨measurable_pi_apply i ht, hU i t ht⟩
    | inter s t _ _ _ hs ht =>
      exact ⟨hs.1.inter ht.1, by rw [S.inter _ _ hs.1 ht.1]; exact hs.2.mul_right ht.2⟩
  apply labSpectral_commutes_of_laws S U _ hf
  intro v
  let := S.finite v
  let := S.finite (U v)
  have mass (s : Set (κ → ℝ)) (hs : MeasurableSet s)
      (h : Commute (unitaryOp U) (S.P s)) : S.law (U v) s = S.law v s := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (S.law (U v)).real s = (S.law v).real s
    rw [S.mass _ _ hs, S.mass _ _ hs]
    have hh := DFunLike.congr_fun h.eq v
    change U (S.P s v) = S.P s (U v) at hh
    rw [← hh, LinearIsometryEquiv.norm_map]
  apply ext_of_generate_finite _ hGen (isPiSystem_generatePiSystem C)
  · intro s hs
    exact mass s (hEvent s hs).1 (hEvent s hs).2
  · exact mass univ MeasurableSet.univ (by rw [S.unit]; exact Commute.one_right _)

end QG.Scalar.Laboratory
