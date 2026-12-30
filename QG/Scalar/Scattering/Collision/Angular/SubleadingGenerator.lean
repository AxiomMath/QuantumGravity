import QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedMeasured
import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredSynthesisCore
import Mathlib.Analysis.Normed.Operator.Banach

/-! The actual fixed-total generator on the scalar angular incident space. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Spectral

open private fixedTotalRestGroup_deriv_iff from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMiddleEvolution
open private mixedMeasuredSynthesis_core_single from QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredSynthesisCore

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

private abbrev subleadingSpectrum (P : futureCone) :=
  D.solution.spectrum D.solution.contraction.fixedPoint P

private theorem subleadingDomain (P : futureCone) :
    fixedTotalFiniteOccupations P P.property ≤ (D.subleadingSpectrum P).operator.domain :=
  Classical.choose (D.solution.entry D.solution.contraction.fixedPoint P).2.2

private theorem subleadingPhysical_pos (P : futureCone) (u : Lp ℂ 2 phaseTwo)
    (n : ℕ) (hn : 0 < n) :
    fixedTotalOccupationSumUnitary P P.property (subleadingInjection u) n = 0 := by
  have hz : subleadingInjection u n = (0 : fixedTotalOccupation n (1,0) unitOccupationTotal_future) :=
    subleadingInjection_apply_pos u n hn
  rw [fixedTotalOccupationSumUnitary_apply, hz, (fixedTotalOccupationUnitary n P P.property).map_zero]
  rfl

private def subleadingPhysicalCore (P : futureCone) (u : Lp ℂ 2 phaseTwo) :
    fixedTotalFiniteOccupations P P.property :=
  ⟨fixedTotalOccupationSumUnitary P P.property (subleadingInjection u),
    ⟨0, subleadingPhysical_pos P u⟩⟩

private def subleadingPhysicalDomain (P : futureCone) :
    Lp ℂ 2 phaseTwo →ₗ[ℂ] (D.subleadingSpectrum P).operator.domain :=
  ((fixedTotalOccupationSumUnitary P P.property).toLinearEquiv.toLinearMap.comp
    subleadingInjection.toLinearMap).codRestrict _
      (fun u => D.subleadingDomain P (subleadingPhysicalCore P u).property)

private def subleadingGeneratorLinear (P : futureCone) :
    Lp ℂ 2 phaseTwo →ₗ[ℂ] AnnularFrame.UnitRestCoefficient :=
  (fixedTotalOccupationSumUnitary P P.property).symm.toLinearEquiv.toLinearMap.comp
    ((D.subleadingSpectrum P).operator.toFun.comp (D.subleadingPhysicalDomain P))

/-- The restriction of the installed generator to scalar incident vectors,
transported to the unit-rest occupation sum. -/
def subleadingGenerator (P : futureCone) :
    Lp ℂ 2 phaseTwo →L[ℂ] AnnularFrame.UnitRestCoefficient := by
  let e := fixedTotalOccupationSumUnitary P P.property
  let S := D.subleadingSpectrum P
  let L := D.subleadingGeneratorLinear P
  let F (p : Lp ℂ 2 phaseTwo × AnnularFrame.UnitRestCoefficient) :=
    (e (subleadingInjection p.1), e p.2)
  have hF : Continuous F := (e.continuous.comp (subleadingInjection.continuous.comp
    continuous_fst)).prodMk (e.continuous.comp continuous_snd)
  have hGraph : (L.graph : Set _) = F ⁻¹' (S.operator.graph : Set _) := by
    ext ⟨u,v⟩
    change (u,v) ∈ L.graph ↔ (u,v) ∈ F ⁻¹' (S.operator.graph : Set _)
    rw [LinearMap.mem_graph_iff, mem_preimage]
    change v = L u ↔ (e (subleadingInjection u), e v) ∈ S.operator.graph
    rw [LinearPMap.mem_graph_iff]
    change v = e.symm (S.operator (D.subleadingPhysicalDomain P u)) ↔
      ∃ z : S.operator.domain, z.val = e (subleadingInjection u) ∧ S.operator z = e v
    constructor
    · intro h
      exact ⟨D.subleadingPhysicalDomain P u, rfl, by rw [h, e.apply_symm_apply]⟩
    · rintro ⟨z,hz,hv⟩
      have hz' : z = D.subleadingPhysicalDomain P u := Subtype.ext hz
      rw [← hz', hv, e.symm_apply_apply]
  have hClosed : IsClosed (L.graph : Set (Lp ℂ 2 phaseTwo × AnnularFrame.UnitRestCoefficient)) := by
    rw [hGraph]
    exact (S.real id measurable_id).isClosed.preimage hF
  exact ContinuousLinearMap.ofIsClosedGraph hClosed

private theorem subleadingGenerator_physical (P : futureCone) (u : Lp ℂ 2 phaseTwo) :
    fixedTotalOccupationSumUnitary P P.property (D.subleadingGenerator P u) =
      (D.subleadingSpectrum P).operator (D.subleadingPhysicalDomain P u) := by
  let e := fixedTotalOccupationSumUnitary P P.property
  let y := (D.subleadingSpectrum P).operator (D.subleadingPhysicalDomain P u)
  change e (e.symm y) = y
  exact e.apply_symm_apply y

/-- The installed rest group differentiates to the restricted generator. -/
theorem subleadingGenerator_hasDerivAt (P : futureCone) (u : Lp ℂ 2 phaseTwo) :
    HasDerivAt (fun s => (fixedTotalRestGroup P P.property (D.groups P)).U s
      (subleadingInjection u)) (Complex.I • D.subleadingGenerator P u) 0 := by
  apply (fixedTotalRestGroup_deriv_iff P P.property _ _ _).mpr
  rw [D.subleadingGenerator_physical]
  exact ((D.solution.entry D.solution.contraction.fixedPoint P).1.2 _ _).mpr
    ⟨(D.subleadingPhysicalDomain P u).property, rfl⟩

/-- Testing in one outgoing occupation gives the corresponding installed
lifted block, including the occupation-zero elastic block. -/
theorem subleadingGenerator_entry (P : futureCone) (u : Lp ℂ 2 phaseTwo)
    (v : fixedTotalFiniteOccupations P P.property) (k : ℕ) (hv : ∀ n ≠ k, v.val n = 0) :
    ⟪v.val, fixedTotalOccupationSumUnitary P P.property (D.subleadingGenerator P u)⟫_ℂ =
      fixedTotalLifted (trialPrescribedBlock A c
        (mixedAdjustmentProfile D.solution.contraction.fixedPoint)) P 0 k 0
        (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P P.property
          (subleadingInjection u))) (fixedTotalOccupationSumWave v.val) := by
  rw [D.subleadingGenerator_physical]
  have he := Classical.choose_spec (D.solution.entry D.solution.contraction.fixedPoint P).2.2
    (subleadingPhysicalCore P u) v
  refine he.trans ?_
  exact mixedMeasuredSynthesis_core_single _ P (subleadingPhysicalCore P u) v k
    (subleadingPhysical_pos P u) hv

end SmoothMixedCollision
end QG.Scalar.Scattering
