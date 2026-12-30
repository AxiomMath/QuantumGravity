import QG.Scalar.Scattering.Collision.Generators.WeightedOrdinaryMeasuredExitBound
import QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitWeightedBound

/-! Summed first logarithmic derivatives in the exact weighted exit space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restLogTotal from QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives
open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private pairDressing from QG.Scalar.Scattering.Collision.Mixed.PhysicalDressedExitSecant
open scoped Interval

open private exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal
open private markedExitMass continuous_markedExitMass
  from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private physicalRestLogCentre exitSpinInclusion
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative

private theorem physicalRestLogCentre_val (c : Constants) (x : ℝ) :
    (physicalRestLogCentre c x : Four) = restLogTotal c x :=
  fixedTotalMixedRestCentre_exp_logCollision c x

private theorem physicalRestLogCentre_mass (c : Constants) (x : ℝ) :
    c.vertex * invariantMass (physicalRestLogCentre c x) = markedExitMass c x := by
  rw [physicalRestLogCentre_val, restLogTotal, invariantMass_rest _ (Real.exp_nonneg _)]
  rfl

set_option maxHeartbeats 2200000 in
/-- The marked row and the ordinary occupation series differentiate on the
positive rest ray, after the same normalized spin inclusion and weights as the value. -/
theorem exists_hasDerivAt_weightedPhysicalExit (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (α : ℝ) (hα : 0 ≤ α) (x : ℝ), markedExitMass c x < 1 →
        ∀ hA : A.Rs ≤ 1/2, ∃ hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2),
          (∀ᶠ y in 𝓝 x, (fixedTotalWeightDecode α hα).compLp
            (fixedTotalWeightedPhysicalMixedColumn A c α (physicalRestLogCentre c y)) =
              fixedTotalPhysicalMixedColumnLp A c (physicalRestLogCentre c y)) ∧
          HasDerivAt (fun y => fixedTotalWeightedPhysicalMixedColumn A c α (physicalRestLogCentre c y))
            ((∑' n : ℕ, (Real.exp (α*n) : ℂ) • exitSpinInclusion n
              (ordinaryMeasuredExitLogJet A c n 1 x (hR n))) +
              (Real.exp α : ℂ) • exitSpinInclusion 1 (markedMeasuredExitLogJet A c 1 x hA)) x := by
  obtain ⟨R₀, _, hR₀p, hR₀c, hValue⟩ := exists_fixedTotalWeightedPhysicalMixedColumn_bound cap hcap
  obtain ⟨R,hRa,hRp,hRc,hR₂,hBudget⟩ := exists_weightedOrdinaryMeasuredExitLogJet_majorant A₀ 1 R₀ hR₀p
  refine ⟨R,hRa,hRp,fun d => (hRc d).trans (hR₀c d),?_⟩
  intro A hχ hR c α hα x hz hA
  have hCut (n : ℕ) : A.R (2+(2+n)) ≤ Real.exp (-2) := (hR _).trans (hR₂ _)
  refine ⟨hCut, ?_⟩
  obtain ⟨B,hBs,hB⟩ := hBudget α hα
  have hN : ∀ᶠ y in 𝓝 x, markedExitMass c y < 1 :=
    (continuous_markedExitMass c).continuousAt.eventually (Iio_mem_nhds hz)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  have hX : x ∈ Ioo (x-δ) (x+δ) := ⟨by linarith, by linarith⟩
  have hI : Ioo (x-δ) (x+δ) ⊆ Metric.ball x δ := by
    intro y hy
    exact Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  obtain ⟨_,_,_,hVal⟩ := hValue c α hα
  have hs (y : ℝ) (hy : markedExitMass c y < 1) := (hVal A (fun d => (hR d).trans (hRc d))
    hA (physicalRestLogCentre c y) (by rwa [physicalRestLogCentre_mass])).1.of_norm
  refine ⟨hN.mono fun y hy => fixedTotalWeightedPhysicalMixedColumn_decode A c
    (physicalRestLogCentre c y) hα (hs y hy), ?_⟩
  exact hasDerivAt_fixedTotalWeightedPhysicalMixedColumn A c α _ _ x hX
    (fun n y => ordinaryMeasuredExitLogJet A c n 1 y (hCut n))
    (markedMeasuredExitLogJet A c 1 x hA) B hBs
    (fun n y _ => by simpa only [physicalRestLogCentre_val] using
      hasDerivAt_ordinaryPhysicalBareExit A c n y (hCut n))
    (by simpa only [physicalRestLogCentre_val] using hasDerivAt_markedPhysicalBareExit A c x hA hz)
    (fun n y hy => hB A hχ hR c n y (hCut n) (hball (hI hy))) (hs x hz)

set_option maxHeartbeats 2200000 in
/-- The measured ordinary and marked derivatives supply the outgoing term
of the signed dressed derivative. The angular operator derivative supplies
the insertion in the same signed integral. -/
theorem exists_hasDerivAt_dressedPhysicalExit (A₀ : CollisionData)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), A.χ = A₀.χ → (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (profile : ℝ → ℝ) (hprofile : ContinuousOn profile (Ioi 0))
          (α : ℝ) (hα : 0 ≤ α) (x : ℝ), markedExitMass c x < 1 →
        ∀ hA : A.Rs ≤ 1/2, ∃ hR : ∀ n, A.R (2+(2+n)) ≤ Real.exp (-2),
          let K (y : ℝ) := (trialMixedRestFibreKernel A c profile hprofile (physicalRestLogCentre c y)).columnOperator
            (H := RestHilbert.E) angularPhase
          let g (y : ℝ) := fixedTotalWeightedPhysicalMixedColumn A c α (physicalRestLogCentre c y)
          let v := (∑' n : ℕ, (Real.exp (α*n) : ℂ) • exitSpinInclusion n
            (ordinaryMeasuredExitLogJet A c n 1 x (hR n))) +
            (Real.exp α : ℂ) • exitSpinInclusion 1 (markedMeasuredExitLogJet A c 1 x hA)
          ∀ (s : ℝ) (D : ExitColumn →L[ℂ] ExitColumn),
            HasDerivAt (fun y => Complex.I • K y) D x →
            HasDerivAt (fun y => fixedTotalDressedPhysicalMixedColumn A c profile hprofile
              (physicalRestLogCentre c y) s)
              ((fixedTotalWeightDecode α hα).compLp
                ((∫ r in 0..s, pairDressing (K x) (s-r) * D * pairDressing (K x) r) (g x) +
                  pairDressing (K x) s v)) x := by
  obtain ⟨R,hRa,hRp,hRc,h⟩ := exists_hasDerivAt_weightedPhysicalExit A₀ cap hcap
  refine ⟨R,hRa,hRp,hRc,?_⟩
  intro A hχ hR c profile hprofile α hα x hz hA
  obtain ⟨hCut,hDecode,hJet⟩ := h A hχ hR c α hα x hz hA
  refine ⟨hCut,?_⟩
  intro K g v s D hD
  exact hasDerivAt_fixedTotalDressedPhysicalMixedColumn_of_weighted A c profile hprofile
    (physicalRestLogCentre c) hα s x g hJet hDecode hD

end QG.Scalar.Scattering
