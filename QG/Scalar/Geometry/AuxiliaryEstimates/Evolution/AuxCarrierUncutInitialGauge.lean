import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetime

/-! The genuine harmonic Cauchy data on the inner localization buffer. -/

noncomputable section
open Filter MeasureTheory Metric Set Matrix QG.ScalarModel QG.Canonical
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Localized evaluation recovers the entire metric and scalar first jet
of the compact-critical entrance. Hence the uncut reconstruction satisfies
the harmonic gauge on this same initial buffer. -/
theorem CarrierUncutComparison.development_entrance_firstJet
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (hρ : 0 < ρ)
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l)
    {V : ReducedComponent → ModeDensity} {G : ReducedRate → ModeDensity}
    (hV : ∀ j l, sourceDensity 2 (a j) l =ᵐ[volume] V j l)
    (hG : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun q => G k q.1 q.2)
    {a₀ : Aux} {y : Amp} {Z : Development} (hZ : CylinderInitialSlice c a₀ y Z)
    (θ : ℝ) (x : Space3)
    (hConfig : ∀ j, evalMode Q (V j) θ x = (carrierField Z j (-1,x) : ℂ))
    (hRate : ∀ k : ReducedRate, evalMode Q (G k) θ x =
      (d4 (carrierField Z k.2) k.1 (-1,x) : ℂ)) :
    let F := U.development θ
    F.1 (0,x) = Z.1 (-1,x) ∧ F.2 (0,x) = Z.2 (-1,x) ∧
    (∀ k i j : Index, d4 (fun p => F.1 p i j) k (0,x) =
      d4 (fun p => Z.1 p i j) k (-1,x)) ∧
    (∀ k : Index, d4 F.2 k (0,x) = d4 Z.2 k (-1,x)) ∧
    waveGauge F.1 (0,x) := by
  intro F
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ,hρ⟩
  have hRead := U.entrance_readout hρ.le θ x
  have hVal (j : ReducedComponent) : U.configurationField θ j (0,x) = carrierField Z j (-1,x) := by
    rw [hRead.1,evalMode_congr_ae Q θ x (hV j),hConfig,Complex.ofReal_re]
  have hVelocity (k : ReducedRate) :
      (evalMode Q (fun l ξ => U.state 0 (.inr k) (l,ξ)) θ x).re =
        d4 (carrierField Z k.2) k.1 (-1,x) := by
    rw [hRead.2,evalMode_congr_ae Q θ x (cylinder_ae_section (hG k)),hRate,Complex.ofReal_re]
  have hD4 (j : ReducedComponent) (k : Index) :
      d4 (U.configurationField θ j) k (0,x) = d4 (carrierField Z j) k (-1,x) :=
    ((hU.configuration_contDiffOn_two hEntrance θ j).2.1 _ ⟨h0,mem_univ _⟩ k).trans
      (hVelocity (k,j))
  have hMetric : F.1 (0,x) = Z.1 (-1,x) := by
    ext i j
    change flat4 i j + U.configurationField θ (.inl (i,j)) (0,x) = _
    rw [hVal]
    simp only [carrierField,Sum.elim_inl]
    ring
  have hMetricJet (k i j : Index) :
      d4 (fun p => F.1 p i j) k (0,x) = d4 (fun p => Z.1 p i j) k (-1,x) := by
    change d4 (fun p => flat4 i j + U.configurationField θ (.inl (i,j)) p) k (0,x) = _
    simp only [d4,fderiv_const_add]
    have h := hD4 (.inl (i,j)) k
    simpa only [carrierField,Sum.elim_inl,d4,fderiv_sub_const] using h
  refine ⟨hMetric,hVal (.inr ()),hMetricJet,fun k => hD4 (.inr ()) k,?_⟩
  intro k
  simpa only [waveGauge,connection,hMetric,hMetricJet] using hZ.gauge x k

end QG.Scalar.Geometry.AuxiliaryPrice
