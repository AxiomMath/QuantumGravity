import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupation
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import QG.Scalar.Scattering.Radial.OccupationLogMass

/-! The exact mass and boost chart of the conditional occupation measure. -/

noncomputable section
open MeasureTheory Measure Set Filter
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

theorem unitOccupationTotal_future : ((1 : ℝ), (0 : Space3)) ∈ futureCone := by
  change ‖(0 : Space3)‖ < 1
  simp

/-- The canonical map from the unit-rest shell and its global momentum inverse. -/
def fixedTotalShellEquiv (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    Shell (2+n) ≃ᵐ Shell (2+n) where
  toFun q i := momentumMap (pairBoost P hP) (invariantMass P • q i)
  invFun p i := (invariantMass P)⁻¹ • momentumMap (inverseBoost (pairBoost P hP)) (p i)
  left_inv q := by
    funext i
    simp [smul_smul, (invariantMass_pos_of_future P hP).ne']
  right_inv p := by
    funext i
    simp [smul_smul, (invariantMass_pos_of_future P hP).ne']
  measurable_toFun := Measurable.of_eval fun i =>
    (continuous_momentumMap (pairBoost P hP)).measurable.comp
      ((measurable_pi_apply i).const_smul (invariantMass P))
  measurable_invFun := Measurable.of_eval fun i =>
    ((continuous_momentumMap (inverseBoost (pairBoost P hP))).measurable.comp
      (measurable_pi_apply i)).const_smul (invariantMass P)⁻¹

theorem fixedTotalShellEquiv_apply (n : ℕ) (P : Four) (hP : P ∈ futureCone) (q : Shell (2+n)) :
    fixedTotalShellEquiv n P hP q = shellAt q (invariantMass P) P := by
  funext i
  change ((pairBoost P hP).L (nullVec (invariantMass P • q i))).2 =
    (boostTo P (invariantMass P • nullVec (q i))).2
  have hm := invariantMass_pos_of_future P hP
  have hnull : nullVec (invariantMass P • q i) = invariantMass P • nullVec (q i) :=
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm.le]) rfl
  rw [hnull]
  rfl

theorem fixedTotalShellEquiv_perm (n : ℕ) (P : Four) (hP : P ∈ futureCone)
    (σ : Equiv.Perm (Fin (2+n))) (q : Shell (2+n)) :
    fixedTotalShellEquiv n P hP (q ∘ σ) = fixedTotalShellEquiv n P hP q ∘ σ := rfl

theorem fixedTotalShellEquiv_symm_perm (n : ℕ) (P : Four) (hP : P ∈ futureCone)
    (σ : Equiv.Perm (Fin (2+n))) (q : Shell (2+n)) :
    (fixedTotalShellEquiv n P hP).symm (q ∘ σ) = (fixedTotalShellEquiv n P hP).symm q ∘ σ := rfl

/-- The fixed-total phase measure includes the coarea factor `m^(2n)`. -/
theorem occupationFibreMeasure_shellEquiv (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    occupationFibreMeasure n P = ENNReal.ofReal (invariantMass P ^ (2*n)) •
      Measure.map (fixedTotalShellEquiv n P hP) (occupationRestMeasure n) := by
  let e := fixedTotalShellEquiv n P hP
  ext s hs
  let F : Shell (2+n) → ℝ≥0∞ := s.indicator 1
  have hF : Measurable F := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs, lintegral_occupationFibreMeasure n P hF,
    occupationFibreIntegral_shellAt n P hP hF, Measure.smul_apply, ← lintegral_indicator_one hs,
    lintegral_map hF e.measurable]
  have hFe : Measurable (fun q => F (e q)) := hF.comp e.measurable
  rw [lintegral_occupationRestMeasure n hFe]
  congr 1
  apply congrArg (occupationFibreIntegral n (1, 0))
  funext q
  change F (shellAt q (invariantMass P) P) = F (fixedTotalShellEquiv n P hP q)
  rw [fixedTotalShellEquiv_apply]

theorem measurePreserving_fixedTotalShellEquiv (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    MeasurePreserving (fixedTotalShellEquiv n P hP)
      (ENNReal.ofReal (invariantMass P ^ (2*n)) • occupationRestMeasure n)
      (occupationFibreMeasure n P) := by
  refine ⟨(fixedTotalShellEquiv n P hP).measurable, ?_⟩
  rw [Measure.map_smul _ (fixedTotalShellEquiv n P hP).measurable.aemeasurable,
    ← occupationFibreMeasure_shellEquiv n P hP]

theorem quasiMeasurePreserving_fixedTotalShellEquiv (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    QuasiMeasurePreserving (fixedTotalShellEquiv n P hP)
      (occupationRestMeasure n) (occupationFibreMeasure n P) := by
  let e := fixedTotalShellEquiv n P hP
  have hm : ENNReal.ofReal (invariantMass P ^ (2*n)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (invariantMass_pos_of_future P hP) _)).ne'
  refine ⟨e.measurable, ?_⟩
  rw [occupationFibreMeasure_shellEquiv n P hP]
  intro s hs
  exact (mul_eq_zero.mp (show ENNReal.ofReal (invariantMass P ^ (2*n)) *
      Measure.map e (occupationRestMeasure n) s = 0 from hs)).resolve_left hm

end QG.Scalar.Scattering
