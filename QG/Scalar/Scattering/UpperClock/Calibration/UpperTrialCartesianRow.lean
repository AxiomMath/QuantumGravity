import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCompactKernel
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDirectOperator
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialCarrier

/-! Compact trial coefficients as bounded Cartesian rows. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)
open private trialCoefficientBox from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCompactKernel

private def trialShellSnoc (n : ℕ) : Shell n × Space3 ≃ᵐ Shell (n+1) where
  toFun z := Fin.snoc z.1 z.2
  invFun z := (fun i => z i.castSucc, z (Fin.last n))
  left_inv z := by simp
  right_inv z := by
    funext i
    refine Fin.lastCases (by simp) (fun j => by simp) i
  measurable_toFun := measurable_shell_snoc n
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last n))

private def trialIncomingChart (c : Constants) (n : ℕ) :
    Space3 × (Shell n × Space3) ≃ᵐ Shell ((n+1)+1) :=
  ((MeasurableEquiv.refl Space3).prodCongr (trialShellSnoc n)).trans
    (trialSpatialChart c (n+1))

private theorem trialIncomingChart_preserving (c : Constants) (n : ℕ) :
    MeasurePreserving (trialIncomingChart c n)
      ((trialSpatialMeasure c).prod ((volume : Measure (Shell n)).prod volume)) volume :=
  (trialSpatialChart_measurePreserving c (n+1)).comp
    ((MeasurePreserving.id (trialSpatialMeasure c)).prod (shell_snoc_volume_preserving n))

private def trialIncomingLp (c : Constants) (n : ℕ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (trialIncomingChart c n) (trialIncomingChart_preserving c n)
    (E := ℂ) (p := 2)

/-- The squared operator bound from the uniform Hilbert–Schmidt price. -/
def spatialTrialRowPrice (m n : ℕ) (R C : ℝ) : ℝ :=
  C^2 * ((volume : Measure (Shell m)).prod ((volume : Measure (Shell n)).prod volume)).real
    (trialCoefficientBox m n R)

private theorem spatialTrialRowPrice_nonneg (m n : ℕ) (R C : ℝ) :
    0 ≤ spatialTrialRowPrice m n R C := by
  unfold spatialTrialRowPrice
  exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

private theorem spatialTrialEnergy_measurable (n : ℕ) :
    Measurable (fun z : Space3 × Shell n => ∑ i, ‖z.2 i‖) :=
  Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).norm

variable {m n : ℕ} {R C : ℝ} (c : Constants)
variable {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
variable (hR : 0 ≤ R) (hmK : Measurable K) (hC : ∀ z, ‖K z‖ ≤ C)
variable (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

private def spatialTrialCartesianDirect (t : ℝ) :=
  spatialTrialDirectOperator (trialSpatialMeasure c) (volume : Measure (Shell n))
    (volume : Measure (Shell m)) (trialPairTotal_measurable c n) (spatialTrialEnergy_measurable n)
    (spatialTrialCoefficient_measurable c hmK)
    (Eventually.of_forall fun P => spatialTrialCoefficient_HilbertSchmidt c hR hmK hC hK P)
    (spatialTrialRowPrice_nonneg m n R C) t

/-- The row with one spatial conservation delta, on the usual
Cartesian Lebesgue spaces. Time enters through the exact free phase
of the incoming legs. -/
def spatialTrialCartesianRow (t : ℝ) :
    Lp ℂ 2 (volume : Measure (Shell ((n+1)+1))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Shell (m+1))) :=
  (trialSpatialLp c m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((spatialTrialCartesianDirect c hR hmK hC hK t).comp
      (trialIncomingLp c n).toContinuousLinearMap)

/-- Compensating the Jacobian is entirely in the base measure. The
integral row uses unscaled Lebesgue measure on the remaining legs. -/
theorem spatialTrialCartesianRow_ae_eq (t : ℝ)
    (u : Lp ℂ 2 (volume : Measure (Shell ((n+1)+1)))) :
    trialSpatialLp c m (spatialTrialCartesianRow c hR hmK hC hK t u) =ᵐ[
        (trialSpatialMeasure c).prod (volume : Measure (Shell m))]
      fun y => ∫ z : Shell n × Space3,
        forward c.hbar t (freeTotal c.hbar (atSpatial c y.1 (Fin.snoc z.1 z.2))).1 *
          (K (atSpatial c y.1 y.2, atSpatial c y.1 (Fin.snoc z.1 z.2)) *
            u (atSpatial c y.1 (Fin.snoc z.1 z.2)))
          ∂(volume : Measure (Shell n)).prod volume := by
  have hu := Lp.coeFn_compMeasurePreserving u (trialIncomingChart_preserving c n)
  have ha := spatialTrialDirectOperator_ae_eq (trialSpatialMeasure c) (volume : Measure (Shell n))
    (volume : Measure (Shell m)) (trialPairTotal_measurable c n) (spatialTrialEnergy_measurable n)
    (spatialTrialCoefficient_measurable c hmK)
    (Eventually.of_forall fun P => spatialTrialCoefficient_HilbertSchmidt c hR hmK hC hK P)
    (spatialTrialRowPrice_nonneg m n R C) t (trialIncomingLp c n u)
  filter_upwards [ha, quasiMeasurePreserving_fst (ν := (volume : Measure (Shell m))) |>.ae
    (ae_ae_of_ae_prod hu)] with y hy huy
  change trialSpatialLp c m ((trialSpatialLp c m).symm
    (spatialTrialCartesianDirect c hR hmK hC hK t (trialIncomingLp c n u))) y = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change spatialTrialCartesianDirect c hR hmK hC hK t (trialIncomingLp c n u) y = _ at hy
  rw [hy]
  apply integral_congr_ae
  filter_upwards [huy] with z hz
  change trialIncomingLp c n u (y.1,z) =
    u (atSpatial c y.1 (Fin.snoc z.1 z.2)) at hz
  simp only [spatialTrialCoefficient, trialCartesianForward, hz]

/-- Compact Cartesian rows disperse strongly on every incoming vector. -/
theorem spatialTrialCartesianRow_tendsto (ϑ : Cutoff)
    (u : Lp ℂ 2 (volume : Measure (Shell ((n+1)+1)))) :
    Tendsto (fun t => spatialTrialCartesianRow c hR hmK hC hK t u)
      (cocompact ℝ) (𝓝 0) := by
  have hl := spatialTrialDirectOperator_tendsto (trialSpatialMeasure c) (volume : Measure (Shell n))
    (volume : Measure (Shell m)) (trialPairTotal_measurable c n) (spatialTrialEnergy_measurable n)
    (spatialTrialCoefficient_measurable c hmK)
    (Eventually.of_forall fun P => spatialTrialCoefficient_HilbertSchmidt c hR hmK hC hK P)
    ϑ (spatialTrialRowPrice_nonneg m n R C) (trialIncomingLp c n u)
  exact ((trialSpatialLp c m).symm.continuous.tendsto 0).comp hl |>.congr'
    (Eventually.of_forall fun t => by simp [spatialTrialCartesianRow, spatialTrialCartesianDirect])

end QG.Scalar.Scattering
