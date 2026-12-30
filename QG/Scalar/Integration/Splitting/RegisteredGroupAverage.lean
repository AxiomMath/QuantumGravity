import QG.Scalar.Integration.Splitting.RegisteredGroupIntegral
import QG.Scalar.Integration.Splitting.RegisteredGroupWave
import QG.Scalar.Integration.Splitting.RegisteredGroupGuards
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

/-! On a common bounded energy window the physical conjugation is norm continuous. Its
integral realizes the original strong average. `sp:I:obs:main-mean`. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Every bounded energy window admits the same group action after
the energy average, with the original width and weight. -/
theorem groupEnergyAverage (c : Constants) (out : Bool)
    {I : Set ℝ} (hI : MeasurableSet I) {M : ℝ} (hM : ∀ e ∈ I, |e| ≤ M)
    (δ : ℝ) (T : Op (base c).H) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hWindow : (base c).F.energy.P I * T * (base c).F.energy.P I = T)
    (hT : FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) T) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (relativeEntry_countAverage (base c).F.energy δ T hψ) := by
  let E := (base c).F.energy
  let R (t : ℝ) : Op (base c).H := E.bounded (wave t)
  let Q : Op (base c).H := E.P I
  let V (t : ℝ) := R t * Q
  let F (t : ℝ) := V (t/δ) * T * V (-t/δ)
  have hComm (t : ℝ) : R t * Q = Q * R t := by
    apply ContinuousLinearMap.ext
    intro v
    change E.bounded (wave t) (E.P I v) = E.P I (E.bounded (wave t) v)
    rw [← boundedInd E hI, boundedMul E (waveBB t) (indBB hI),
      boundedMul E (indBB hI) (waveBB t), mul_comm]
  have hF (t : ℝ) : F t = R (t/δ) * T * R (-t/δ) := by
    change (R (t/δ) * Q) * T * (R (-t/δ) * Q) = _
    rw [hComm (-t/δ), ← mul_assoc, mul_assoc (R (t/δ) * Q),
      mul_assoc (R (t/δ)), ← mul_assoc Q, show Q * T * Q = T from hWindow]
  obtain ⟨hV, hBound⟩ := groupWave_continuous E hI hM
  have hc : Continuous V := hV
  have hCont : Continuous F :=
    ((hc.comp (continuous_id.div_const δ)).mul continuous_const).mul
      (hc.comp (continuous_id.neg.div_const δ))
  have hint : Integrable (fun t => ψ t • F t) := by
    refine (hψ.norm.mul_const ‖T‖).mono' (hψ.aestronglyMeasurable.smul
      hCont.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hBound _)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hBound _))))
  have hEq : relativeEntry_countAverage E δ T hψ = ∫ t, ψ t • F t := by
    apply ContinuousLinearMap.ext
    intro v
    rw [relativeEntry_countAverage_apply, ContinuousLinearMap.integral_apply hint]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    change ψ t • R (t/δ) (T (R (-t/δ) v)) = (ψ t • F t) v
    rw [hF]
    rfl
  change FieldAction out _ _ (relativeEntry_countAverage E δ T hψ)
  rw [hEq]
  apply groupFamilies_integral hint
  intro t
  rw [hF]
  exact (((energy_bounded_group c (waveBB _) out).mul hT).mul
    (energy_bounded_group c (waveBB _) out)).smul _

end QG.Scalar.Integration.RegisteredSplitting
