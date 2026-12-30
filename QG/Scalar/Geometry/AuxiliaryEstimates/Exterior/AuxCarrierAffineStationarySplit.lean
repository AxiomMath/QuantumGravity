import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineSpatialTail
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationaryCauchy

/-! The spatial rate split uses the same phasewise stationary Cauchy slice
as the entrance densities. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_slice_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitial

set_option maxRecDepth 4500 in
set_option maxHeartbeats 6000000 in
theorem eventually_carrierAffineSpatialDerivativeSplit_of_stationarySlice (c : Constants) (B L : ℝ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ (V : ReducedComponent → ModeDensity) (G : ReducedRate → ModeDensity),
      (∀ k l, Measurable (G k l)) →
      (∀ k, modeSourceNorm 45 1 (G k) < ∞) →
      (∀ d j l, G (d.succ,j) l =ᵐ[volume] phaseModeDerivative Q d (V j) l) →
      (∀ θ, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) θ
        ∃ (y : Amp) (Z : Development), CylinderInitialSlice c a y Z ∧
        (∀ i, position y i = alongCarrier Q θ (u.q i) ∧ velocity y i = alongCarrier Q θ (u.p i)) ∧
        ∀ k x, evalMode Q (G k) θ x = (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) →
      ∃ T : Axis → ReducedComponent → ModeDensity,
        (∀ d j l, Measurable (T d j l)) ∧
        (∀ d j p, p = 1 ∨ p = 2 →
          modeSourceNorm 45 p (T d j) ≤ K * ENNReal.ofReal (weakScale S^2)) ∧
        ∀ d j l, G (d.succ,j) l =ᵐ[volume]
          (phaseModeDerivative Q d (carrierAffineFreeConfiguration c u j) + T d j) l := by
  obtain ⟨K,hK,hSplit⟩ := eventually_carrierAffineSpatialDerivativeSplit c B L
  refine ⟨K,hK,hSplit.mono ?_⟩
  intro S hSplit Q u hu z hz hZn V G hG hGfinite hGrad hRead
  obtain ⟨T,hT,hTp,hTae⟩ := hSplit Q u hu z hz hZn V G hG hGfinite hGrad (fun θ => by
    let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) θ
    obtain ⟨y,Z,hSlice,hy,hTrace⟩ := hRead θ
    refine ⟨y,hSlice.smooth,hy,fun x => ⟨?_,?_⟩⟩
    · intro d i j
      have hMetric (i j : Index) :
          (fun r => liftMetric c y a r i j) = fun r => Z.1 (-1,r) i j :=
        funext fun r => congrArg (fun g : Tensor => g i j) (hSlice.develops r).1.symm
      have hD (f : Function3) (hf : f ∈ auxFields a) : DifferentiableAt ℝ f x :=
        ((hSlice.regular f hf).1.differentiable (by decide)) x
      rw [hTrace (d.succ,.inl (i,j)) x, harmonicCauchyJet_spatial,
        rawMetricCauchyJet_space c y a x
          (fun i j => by
            change DifferentiableAt ℝ (fun r => liftMetric c y a r i.succ j.succ) x
            rw [hMetric]
            exact (hSlice.metricSmooth _ _).differentiable (by decide) _ |>.comp x
              ((differentiable_const _).prodMk differentiable_id).differentiableAt)
          (hD _ (auxiliarySlot_mem a (true,none)))
          (fun j => hD _ (auxiliarySlot_mem a (true,some j))) d, matD_apply, hMetric,
        partialD_slice_eq ((hSlice.metricSmooth i j).differentiable (by decide) _) d]
      simp only [carrierField, Sum.elim_inl, d4, fderiv_sub_const]
    · intro d
      rw [hTrace (d.succ,.inr ()) x]
      congr 1
      change d4 Z.2 d.succ (-1,x) = partialD (position y sc) d x
      rw [← partialD_slice_eq (hSlice.scalarSmooth.differentiable (by decide) _) d,
        funext (fun r => (hSlice.develops r).2.1)])
  exact ⟨T,hT,hTp,fun d j l => (hGrad d j l).trans (hTae d j l)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
