import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetimeRegularity
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutPhysicalEquation

/-! The metric and scalar reconstructed from the uncut carrier. -/

noncomputable section
open Filter MeasureTheory Metric Set Matrix QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reducedField from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
open private evalMode_zero' from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces

variable {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
  {Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
  (U : CarrierUncutEvolution c P M Q ρ a v₀)

/-- The full configuration, including the original localized entrance. -/
def CarrierUncutEvolution.configurationField (θ : ℝ) (j : ReducedComponent) (p : Four) : ℝ :=
  (evalMode Q (sourceDensity 2 (a j + U.increment p.1 j)) θ p.2).re

/-- The original flat background plus the uncut metric perturbation,
with the scalar read from the same phase and spacetime point. -/
def CarrierUncutEvolution.development (θ : ℝ) : Development :=
  (fun p => reducedMetric (fun j => U.configurationField θ j p),
    U.configurationField θ (.inr ()))

private theorem reducedField_development (θ : ℝ) (j : ReducedComponent) :
    reducedField (U.development θ).1 (U.development θ).2 j =
      fun p => j.elim (fun ij => flat4 ij.1 ij.2) (fun _ => 0) + U.configurationField θ j p := by
  cases j <;> funext p <;> simp [CarrierUncutEvolution.development,reducedField,reducedMetric,flat4]

/-- The uncut Cauchy traces retain the original configuration and all
four prescribed rate densities, at every phase and position. -/
theorem CarrierUncutEvolution.entrance_readout (hρ : 0 ≤ ρ)
    (θ : ℝ) (x : Space3) :
    (∀ j, U.configurationField θ j (0,x) = (evalMode Q (sourceDensity 2 (a j)) θ x).re) ∧
    (∀ k : ReducedRate, evalMode Q (fun l ξ => U.state 0 (.inr k) (l,ξ)) θ x =
      evalMode Q (fun l ξ => v₀ k (l,ξ)) θ x) := by
  have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨neg_nonpos.mpr hρ,hρ⟩
  refine ⟨fun j => ?_, fun k => ?_⟩
  · unfold CarrierUncutEvolution.configurationField
    rw [U.configuration_readout h0 j θ x, U.entrance]
    simp only [Sum.elim_inl]
    have he := evalMode_congr_ae Q θ x (cylinder_ae_section
      (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := phaseFrequencyMeasure)))
    rw [he]
    change (evalMode Q (sourceDensity 2 (a j)) θ x + evalMode Q 0 θ x).re = _
    rw [evalMode_zero',add_zero]
  · rw [U.entrance]
    rfl

/-- The original uncut development solves the coordinate-reduced metric
and scalar equations on the joint open spacetime slab. -/
theorem CarrierUncutComparison.development_reduced
    {S B : ℝ} {u : ℕ → ℝ → CylinderReducedState} (hU : CarrierUncutComparison S B U u)
    (ha : ∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j)))
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    (θ : ℝ) :
    let J := Ioo (-ρ) ρ ×ˢ (univ : Set Space3)
    let Z := U.development θ
    ContDiffOn ℝ 2 Z.1 J ∧ ContDiffOn ℝ 2 Z.2 J ∧
    ∀ p ∈ J, Gauge.ReducedEinsteinScalar c Z.1 Z.2 p := by
  intro J Z
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_univ
  let F := U.configurationField θ
  let R (k : ReducedRate) (p : Four) := (evalMode Q (fun l ξ => U.state p.1 (.inr k) (l,ξ)) θ p.2).re
  let W (k b : Index) (j : ReducedComponent) (p : Four) : ℝ := Fin.cases
    ((evalMode Q (fun l ξ => U.derivative p.1 (.inr (b,j)) (l,ξ)) θ p.2).re)
    (fun i => (evalMode Q (fun l ξ => U.gradient p.1 i (.inr (b,j)) (l,ξ)) θ p.2).re) k
  have hJets (j : ReducedComponent) :
      ContDiffOn ℝ 2 (F j) J ∧ (∀ p ∈ J, ∀ k, d4 (F j) k p = R (k,j) p) ∧
      ∀ p ∈ J, ∀ k b, d4 (d4 (F j) b) k p = W k b j p :=
    hU.configuration_contDiffOn_two hEntrance θ j
  have hMetric : ContDiffOn ℝ 2 Z.1 J := by
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply ADM.contDiffAt_metric_iff.mpr
    intro i j
    exact (contDiffAt_const.add (((hJets (.inl (i,j))).1.contDiffAt (hJ.mem_nhds hp))))
  refine ⟨hMetric,(hJets (.inr ())).1,?_⟩
  intro p hp
  have hN : J ∈ 𝓝 p := hJ.mem_nhds hp
  let z j := F j p
  have hInv : (Z.1 p)⁻¹ 0 0 ≠ 0 := by
    have hn : reducedInverse z 0 0 ≤ -(1/2) := U.inverse_time_neg ha (Ioo_subset_Icc_self hp.1) θ p.2
    change reducedInverse z 0 0 ≠ 0
    exact (show reducedInverse z 0 0 < 0 by linarith only [hn]).ne
  apply (reducedEinsteinScalar_iff_acceleration c z Z.1 Z.2 p rfl hInv
    (hMetric.contDiffAt hN) ((hJets (.inr ())).1.contDiffAt hN)).mpr
  intro j
  let f := reducedField Z.1 Z.2 j
  have hFirst (q : Four) (k : Index) : d4 f k q = d4 (F j) k q := by
    change d4 (reducedField (U.development θ).1 (U.development θ).2 j) k q = _
    rw [reducedField_development U θ j]
    simp only [d4, fderiv_const_add, F]
  have hSecond (b k : Index) : d4 (d4 f b) k p = W k b j p := by
    have he : d4 f b =ᶠ[𝓝 p] d4 (F j) b :=
      (show ∀ᶠ q in 𝓝 p, q ∈ J from hN).mono fun q _ => hFirst q b
    rw [d4,he.fderiv_eq (𝕜 := ℝ)]
    exact (hJets j).2.2 p hp k b
  have hFirstRate (k : ReducedRate) : d4 (reducedField Z.1 Z.2 k.2) k.1 p = R k p := by
    change d4 (reducedField (U.development θ).1 (U.development θ).2 k.2) k.1 p = _
    rw [reducedField_development U θ k.2]
    simp only [d4, fderiv_const_add]
    exact (hJets k.2).2.1 p hp k.1
  change d4 (d4 f 0) 0 p = reducedAcceleration c z j
    (fun k => d4 (reducedField Z.1 Z.2 k.2) k.1 p)
    (fun i b => d4 (d4 f b) i.succ p)
  simp only [hFirstRate,hSecond]
  exact (U.time_readout p.1 hp.1 (.inr (0,j)) θ p.2).unique
    (U.hasDerivAt_velocity_readout ha hp.1 θ p.2 j)

end QG.Scalar.Geometry.AuxiliaryPrice
