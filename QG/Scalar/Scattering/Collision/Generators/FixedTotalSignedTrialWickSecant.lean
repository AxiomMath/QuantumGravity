import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalSignedCutFamily
import QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedGeneratorCutSecant
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetCompression
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogLift
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogLift

/-! Identification of the actual signed cutoff with its four differentiated rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private cut from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution
open private fixedTotalOccupationCoreElement_cut from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalWeightedEvolution
open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription
open private trialQuarticBlock_integrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "RestSum" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future

private theorem fixedTotalLiftElement_add_of_integrable
    (M L : BlockLaw) {P : Four} {hP : P ∈ futureCone}
    (hM : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hL : ∀ N, FixedTotalCompressionIntegrable L P hP N)
    (N : ℕ) (u v : FixedTotalOccupationSum P hP) :
    fixedTotalLiftElement (M+L) P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) =
      fixedTotalLiftElement M P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) +
      fixedTotalLiftElement L P N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) := by
  simp only [← fixedTotalOccupationCoreElement_cut]
  exact fixedTotalOccupationCoreElement_add_blocks M L hM hL (cut N u) (cut N v)

private def restTrialPoint (c : Constants) (x : ℝ) : futureCone :=
  ⟨(Real.exp (logMassOfLogCollision c x),0),
    by simpa [futureCone] using Real.exp_pos (logMassOfLogCollision c x)⟩

private def quarticRestWickCut (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (N : ℕ) (u v : RestSum) (x : ℝ) : ℂ :=
  let P := restTrialPoint c x
  let e := fixedTotalOccupationSumUnitary P P.property
  fixedTotalLiftElement (trialQuarticBlock A c profile) P N (fixedTotalOccupationSumWave (e u))
    (fixedTotalOccupationSumWave (e v))

set_option maxHeartbeats 2000000 in
/-- The actual transported signed trial matrix has exactly the ordinary
and both marked zeroth jets, plus the original quartic Wick row. -/
theorem fixedTotalSignedTrialWickCut_pairing
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hp : Measurable profile) {B : ℝ} (hB : ∀ t > 0, |profile t| ≤ B)
    (hRatio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) (hR : ∀ d, A.R d ≤ Real.exp (-2))
    (N : ℕ) (x : ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let P := restTrialPoint c x
    ∀ (T : Op (fixedTotalOccupationSumHilbert P P.property))
      (_hT : ∀ (u v : FixedTotalOccupationSum P P.property),
        ⟪v,T u⟫_ℂ = fixedTotalLiftElement (trialPrescribedBlock A c profile) P N
          (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v)),
    (∀ M, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) P P.property M) →
    ∀ (u v : RestSum),
      let a := fixedTotalWeightDecode α hα u
      let b := fixedTotalWeightCut β hβ N v
      ⟪v,fixedTotalSignedWeightedGeneratorCut α β hα hβ N (fixedTotalWickCutToRest P P.property T) u⟫_ℂ =
        Complex.I * (quarticRestWickCut A c profile N a b x +
          (fixedTotalOriginalMarkFiniteLogJet A c N 0 a b x +
            fixedTotalAddedMarkFiniteLogJet A c N 0 a b x) +
          fixedTotalRestOrdinaryFiniteLogJet A c univ N 0 a b x) := by
  intro P T hT hOrd u v a b
  obtain ⟨_,_,ho⟩ := exists_fixedTotalOriginalMark_bound A c hRatio
  obtain ⟨_,_,ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  have hO := fixedTotalMarked_compressionIntegrable (originalMarkBlock A c)
    (fixedTotalOriginalMark_support A c) (fun n u v => (ho P.property n u v).1)
    (fun n u v => (ho P.property n u v).2.1)
  have hA := fixedTotalMarked_compressionIntegrable (addedMarkBlock A c)
    (fixedTotalAddedMark_support A c) (fun n u v => (ha P.property n u v).1)
    (fun n u v => (ha P.property n u v).2.1)
  have hQ := trialQuarticBlock_integrable A c profile hp hB (hP := P.property)
  have hBoth (n : ℕ) := fixedTotalCompressionIntegrable_add _ _ (hO n) (hA n)
  have hQM (n : ℕ) := fixedTotalCompressionIntegrable_add _ _ (hQ n) (hBoth n)
  change ⟪v, fixedTotalWeightCut β hβ N (Complex.I • fixedTotalWickCutToRest P P.property T a)⟫_ℂ = _
  rw [inner_fixedTotalWeightCut_swap, inner_smul_right,
    fixedTotalWickCutToRest_pairing (trialPrescribedBlock A c profile) N T hT]
  rw [fixedTotalLiftElement_congr_active _ _
    (fun a b => trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary A c profile
      _ _ (by omega) (by omega))]
  unfold trialQuarticMarkedBlock
  rw [fixedTotalLiftElement_add_of_integrable _ _ hQM hOrd]
  rw [fixedTotalLiftElement_add_of_integrable _ _ hQ hBoth,
    fixedTotalLiftElement_add_of_integrable _ _ hO hA]
  rw [fixedTotalOriginalMarkFiniteLogJet_zero A c hRatio,
    fixedTotalAddedMarkFiniteLogJet_eq A c hRs, addedMarkRelativeLogBlock_zero,
    pow_zero, one_smul, fixedTotalRestOrdinaryFiniteLogJet_zero_eq A c univ _ _ _ _ hR]
  rfl

end QG.Scalar.Scattering
