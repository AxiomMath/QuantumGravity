import QG.Scalar.Geometry.ForwardRates.ForwardThreeValueJets
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixValueJets
import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual
import QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongPairing
import QG.Scalar.Geometry.Dirichlet.Descent

/-! The stationary residual on a completed order-three neighborhood of
the physical entrance. Its weak pairing uses the canonical auxiliary
variables and compact tests on the physical comparison set. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private phaseThreeValueBoundedMap from QG.Scalar.Geometry.ForwardRates.ForwardThreeValueJets
open private continuationCentreValue_memLp_six from QG.Scalar.Geometry.MassVariation.MassRayEntranceStrongResidual

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- One completed ball has a common positive determinant interval at
every point in space, including for completed inputs with no smooth representative. -/
theorem phaseThreeCompletedValue_det_range_family {ι : Type*} {y : ι → Amp} {a : ι → Aux}
    (hA : ∀ t, SpatialJetMemLp ∞ (fun x => (baseDensityValues units (y t) (a t) x).coords))
    {R m : ℝ} (hm : 0 < m)
    (hmargin : ∀ t x, ‖(baseDensityValues units (y t) (a t) x).coords‖ ≤ R ∧
      m ≤ (baseDensityValues units (y t) (a t) x).metric.det) :
    ∃ r > (0 : ℝ), ∃ m' M : ℝ, 0 < m' ∧ m' ≤ M ∧
      ∀ t, ∀ z ∈ Metric.ball (0 : StrongPhaseThreeParameter) r, ∀ x,
        let D := (DensityValues.ofCoords (phaseThreeCompletedValue (hA t) z x)).metric.det
        m' ≤ D ∧ D ≤ M := by
  let det (v : ValueCoordinates) := (DensityValues.ofCoords v).metric.det
  let K := Metric.closedBall (0 : ValueCoordinates) (R + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨e,he,hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous valueCoord_det_continuous.continuousOn) (m / 2) (half_pos hm)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn valueCoord_det_continuous.continuousOn
  let B := phaseThreeValueBoundedMap [] (by simp)
  let r := min 1 e / (‖B‖ + 1)
  have hr : 0 < r := div_pos (lt_min zero_lt_one he) (by positivity)
  refine ⟨r,hr,m / 2,max (m / 2) M,half_pos hm,le_max_left _ _,fun t z hz x => ?_⟩
  let V₀ (x : Space3) := (baseDensityValues units (y t) (a t) x).coords
  let V (z : StrongPhaseThreeParameter) := phaseThreeCompletedValue (hA t) z
  have hdiff (z : StrongPhaseThreeParameter) (x : Space3) :
      ‖V z x - V₀ x‖ ≤ ‖B‖ * ‖z‖ := by
    have heq : V z x = V₀ x + B z x := rfl
    rw [heq, add_sub_cancel_left]
    exact (BoundedContinuousFunction.norm_coe_le_norm (B z) x).trans (B.le_opNorm z)
  have h₀ : V₀ x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hmargin t x).1.trans (le_add_of_nonneg_right zero_le_one)
  have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hsmall : ‖B‖ * ‖z‖ < min 1 e := by
    calc
      ‖B‖ * ‖z‖ ≤ (‖B‖ + 1) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < min 1 e := by
        rw [mul_comm]
        exact (lt_div_iff₀ (show 0 < ‖B‖ + 1 by positivity)).mp hz'
  have h₁ : V z x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖V z x‖ = ‖V₀ x + (V z x - V₀ x)‖ := by rw [add_sub_cancel]
      _ ≤ R + 1 := (norm_add_le _ _).trans (add_le_add (hmargin t x).1
        ((hdiff z x).trans (hsmall.le.trans (min_le_left _ _))))
  have hnear := hunif (V z x) h₁ (V₀ x) h₀ (by
    rw [dist_eq_norm]
    exact (hdiff z x).trans_lt (hsmall.trans_le (min_le_right _ _)))
  change m / 2 ≤ det (V z x) ∧ det (V z x) ≤ max (m / 2) M
  have hfloor : m ≤ det (V₀ x) := (hmargin t x).2
  change dist (det (V z x)) (det (V₀ x)) < m / 2 at hnear
  rw [Real.dist_eq] at hnear
  have hupper : |det (V z x)| ≤ M := by simpa only [det, Real.norm_eq_abs] using hM _ h₁
  exact ⟨by linarith [(abs_lt.mp hnear).1], (le_abs_self _).trans (hupper.trans (le_max_right _ _))⟩

/-- One completed ball has a common positive determinant interval at
every point in space, including for completed inputs with no smooth representative. -/
theorem phaseThreeCompletedValue_det_range {y : Amp} {a : Aux}
    (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    {R m : ℝ} (hm : 0 < m)
    (hmargin : ∀ x, ‖(baseDensityValues units y a x).coords‖ ≤ R ∧
      m ≤ (baseDensityValues units y a x).metric.det) :
    ∃ r > (0 : ℝ), ∃ m' M : ℝ, 0 < m' ∧ m' ≤ M ∧
      ∀ z ∈ Metric.ball (0 : StrongPhaseThreeParameter) r, ∀ x,
        let D := (DensityValues.ofCoords (phaseThreeCompletedValue hA z x)).metric.det
        m' ≤ D ∧ D ≤ M := by
  obtain ⟨r,hr,m',M,hm',hM,hdet⟩ := phaseThreeCompletedValue_det_range_family
    (ι := Unit) (fun _ => hA) hm (fun _ => hmargin)
  exact ⟨r,hr,m',M,hm',hM,hdet ()⟩

private theorem threeAuxiliaryIncrement_zero_phaseThree : threeAuxiliaryIncrement 0 = 0 := by
  simp [threeAuxiliaryIncrement]
  rfl

private theorem phaseThreeAuxiliary_zero (a : Aux) : phaseThreeAuxiliary a 0 = a := by
  rw [phaseThreeAuxiliary, Prod.snd_zero, threeAuxiliaryIncrement_zero_phaseThree, add_zero]

private theorem phaseThreeSchwartzAuxiliary_zero : PhaseThreeSchwartzAuxiliary 0 :=
  ⟨fun _ => 0, fun _ => by rw [map_zero]; rfl⟩

private theorem weakVariation_phaseThree_congr {Y W : Amp} (hY : SmoothEnergy Y) (hW : SmoothEnergy W)
    (he : coordinates 3 Y = coordinates 3 W) (a v : Aux) :
    weakVariation units Y a v = weakVariation units W a v := by
  have hae := SmallBranch.ae_eq_of_coordinates_eq (hY 3) (hW 3) he
  simp only [weakVariation, baseDensityValues, baseDensityRates, data_congr hae]


end QG.Scalar.Geometry.Dirichlet
