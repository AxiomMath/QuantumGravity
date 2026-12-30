import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAveraging
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFreeOptical
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleCurvatureFourier

/-! The polar Fourier trace on the original matched cone. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

open private markedPoint generator from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOddAcceleration

/-- The degree-two polar profile of an annular probe is the vertex-anchored
trace with the positively rotated Fourier coefficient. -/
theorem polarQuadrupoleProfile_eq_annularTrace
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0) :
    EqOn (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j))
      (oddQuadrupoleAnnularTrace s b (polarQuadrupolePhysicalWeight c H j (2 * I.center) z))
      (Ioi 0) := by
  apply polarQuadrupoleProfile_eq_annularTrace_of_opticalData hz U H j hs hSupp
  refine ⟨?_,matchedSky_polarRadiusStrain_continuousOn hz hU H j⟩
  intro r hr
  let T := 2 * I.center
  obtain ⟨hStrain,hPolar⟩ := polarQuadrupole_weightedStrain_hasDerivAt hz hU H j hr
  obtain ⟨hMaster,hOdd⟩ := oddQuadrupole_master_hasSecondDerivative c H j
    (rotateTensorAmplitude_annular hz) T hs (fun k hk => rotateTensorAmplitude_zero (hSupp k hk)) hr
  refine ⟨hStrain,hMaster,hPolar.differentiableAt,hOdd.differentiableAt,?_⟩
  rw [hPolar.deriv,hOdd.deriv]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun n => ?_
  exact congrArg (fun a : ℝ => r^2 * a)
    (polarQuadrupole_screenOpticalCurvature_eq_rotated c H j hz (markedPoint T r n.val)
      (mem_sphere_zero_iff_norm.mp n.property))

/-- The signed degree-two polar pairing holds on the full positive ray
against each continuous cut supported away from the vertex. -/
theorem polarQuadrupoleMatchedFlux
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {a b : ℝ}, 0 < a → (∀ r ≤ a, g r = 0) → (∀ r ≥ b, g r = 0) →
      let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) r *
        tensorT g r
      IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
        (∫ k in momentumAnnulus s t, polarQuadrupolePhysicalWeight c H j (2 * I.center) z k *
          oddQuadrupolePositiveTransform g k).re := by
  obtain ⟨s,t,hs,hst,hSupp⟩ := hz.2.2
  refine ⟨s,t,hs,hst,?_⟩
  intro g hg a b ha h₀ h₁
  exact polarQuadrupoleMatchedFlux_of_annularTrace hz U H j hs hst hSupp
    (polarQuadrupoleProfile_eq_annularTrace hz hU H j hs hSupp) hg ha h₀ h₁


end QG.Scalar.Laboratory
