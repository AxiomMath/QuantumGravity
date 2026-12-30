import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak

/-! Pair the subtracted reopening equation on the two ADM slices with the
same compact auxiliary test. The free insertion cancels by transversality. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private flatRateForm_shiftBy from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxADMWeak
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private flatTransverse_pointwise momentum_test_integral from
  QG.Scalar.Geometry.Dirichlet.FlatTransverse

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4000 in
theorem carrierReopen_compact_densityDifference {c : Constants} {Q θ : ℝ}
    {s : ℕ} (hs : 1 ≤ s) {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph s Q)
    {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (hGraph : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q G F j l)
    (hF : ∀ i j l, Measurable (F i j l))
    (hMass : modeSourceNorm s 1 (fluxSourceMass F) < ∞)
    (H₀ H₁ : Space3 → DensityValues) (D₀ D₁ : Space3 → DensityRates)
    (hDet₀ : ∀ x, 0 < (H₀ x).metric.det) (hDet₁ : ∀ x, 0 < (H₁ x).metric.det)
    {y : Amp} (hy : SmoothEnergy y)
    (hqtrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hqdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0)
    (hptrace : ∀ x, ∑ i, velocity y (tt i i) x = 0)
    (hpdiv : ∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0)
    (hRate : let a := reconstructedAux Q (fun j => graphDensity s (z j)) θ
      ∀ x, D₁ x = ((D₀ x).shiftBy (baseDensityRates c y 0 x) 1).shiftBy
        (ratesOfJet (auxiliaryJetAt a x)) 1)
    (hV : ∀ j x, (evalMode Q (G j) θ x).re =
      valueSource c (H₁ x) (D₁ x) (D₁ x) j - valueSource c (H₀ x) (D₀ x) (D₀ x) j)
    (hFlux : ∀ i j x, (evalMode Q (F i j) θ x).re =
      fluxSource c (H₁ x) (D₁ x) (j,i) - fluxSource c (H₀ x) (D₀ x) (j,i))
    {v : Aux} (hv : QG.ScalarModel.variation v) :
    let delta (x : Space3) := fderiv ℝ (densityAtJet c (H₁ x) (D₁ x)) 0 (auxiliaryJetAt v x) -
      fderiv ℝ (densityAtJet c (H₀ x) (D₀ x)) 0 (auxiliaryJetAt v x)
    Integrable delta ∧ (∫ x, delta x) = 0 := by
  intro delta
  let b := fun j => graphDensity s (z j)
  let a := reconstructedAux Q b θ
  let cell (j : AuxiliarySlot) (x : Space3) :=
    auxiliarySlot v j x * (evalMode Q (G j) θ x).re +
    ∑ i, partialD (auxiliarySlot v j) i x * (evalMode Q ((flatFluxModes c Q b + F) i j) θ x).re
  have hCell (j : AuxiliarySlot) : Integrable (cell j) ∧ (∫ x, cell j x) = 0 :=
    phasewise_graphFixedPoint_weakFlux hs θ hGraph j ((hv _ (auxiliarySlot_mem v j)).2 1)
      (hv _ (auxiliarySlot_mem v j)).1 hF hMass
  have hRead (i : Axis) (j : AuxiliarySlot) (x : Space3) :
      (evalMode Q ((flatFluxModes c Q b + F) i j) θ x).re =
        physicalVacuumFlux c a x i j +
          (fluxSource c (H₁ x) (D₁ x) (j,i) - fluxSource c (H₀ x) (D₀ x) (j,i)) := by
    let f := flatFluxModes c Q b i j
    have hfm := flatFluxModes_graph_mass s c z i j
    have hFn := (modeSourceNorm_fluxMode_le hF i j).trans_lt hMass
    change (evalMode Q (f + F i j) θ x).re = _
    rw [evalMode_add Q θ x (fun l => (hfm.1 l).aestronglyMeasurable)
      (fun l => (hF i j l).aestronglyMeasurable) hfm.2 hFn, Complex.add_re,
      evalMode_flatFluxModes_physical Q θ hs hz c x i j, hFlux i j x]
  let free (x : Space3) := flatRateForm c (baseDensityRates c y 0 x) (ratesOfJet (auxiliaryJetAt v x))
  have hPoint (x : Space3) : delta x = free x + ∑ j, cell j x := by
    let J := auxiliaryJetAt v x
    have h₀ := residual_sources c (H₀ x) (D₀ x) J (hDet₀ x)
    have h₁ := residual_sources c (H₁ x) (D₁ x) J (hDet₁ x)
    have hVac : flatRateForm c (ratesOfJet (auxiliaryJetAt a x)) (ratesOfJet J) =
        ∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * partialD (auxiliarySlot v j) i x :=
      flatRateForm_physicalVacuumFlux c a v x
    have hFlat : flatRateForm c (D₁ x) (ratesOfJet J) =
        flatRateForm c (D₀ x) (ratesOfJet J) + free x +
          ∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * partialD (auxiliarySlot v j) i x := by
      rw [hRate x, flatRateForm_shiftBy, flatRateForm_shiftBy, hVac]
    rw [hFlat] at h₁
    rw [Fintype.sum_prod_type (fun l : AuxiliarySlot × Axis =>
      fluxSource c (H₀ x) (D₀ x) l * J (.inr l))] at h₀
    rw [Fintype.sum_prod_type (fun l : AuxiliarySlot × Axis =>
      fluxSource c (H₁ x) (D₁ x) l * J (.inr l))] at h₁
    have hS : (∑ j, cell j x) =
        (∑ j, valueSource c (H₁ x) (D₁ x) (D₁ x) j * J (.inl j)) -
        (∑ j, valueSource c (H₀ x) (D₀ x) (D₀ x) j * J (.inl j)) +
        (∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * J (.inr (j,i))) +
        (∑ j : AuxiliarySlot, ∑ i : Axis, fluxSource c (H₁ x) (D₁ x) (j,i) * J (.inr (j,i))) -
        (∑ j : AuxiliarySlot, ∑ i : Axis, fluxSource c (H₀ x) (D₀ x) (j,i) * J (.inr (j,i))) := by
      simp_rw [cell, hV, hRead, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [J, auxiliaryJetAt, auxiliaryJet, mul_comm]
      ring
    rw [hS]
    change fderiv ℝ (densityAtJet c (H₁ x) (D₁ x)) 0 J -
      fderiv ℝ (densityAtJet c (H₀ x) (D₀ x)) 0 J = _
    have hVac' : (∑ j : AuxiliarySlot, ∑ i : Axis,
        physicalVacuumFlux c a x i j * partialD (auxiliarySlot v j) i x) =
        ∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * J (.inr (j,i)) := rfl
    rw [hVac'] at h₁
    dsimp only [free]
    linarith only [h₁, h₀]
  have hFree : Integrable free := by
    have hY (t : Bool) (j : Axis) :
        HasCompactSupport (auxiliarySlot v (t, some j)) ∧
          ContDiff ℝ 1 (auxiliarySlot v (t, some j)) :=
      let h := hv _ (auxiliarySlot_mem v (t, some j))
      ⟨h.1,h.2 1⟩
    have hu := (momentum_test_integral c hy hpdiv v.1.2 (hY false)).1
    have hw := (momentum_test_integral c hy hpdiv v.2.2 (hY true)).1
    refine ((hu.const_mul (4 * c.gamma)).add (hw.const_mul 2)).congr ?_
    exact .of_forall (fun x => (flatTransverse_pointwise c hy hqtrace hqdiv hptrace v x).symm)
  have he : delta = fun x => free x + ∑ j, cell j x := funext hPoint
  rw [he]
  have hsum : Integrable (fun x => ∑ j, cell j x) :=
    integrable_finsetSum _ fun j _ => (hCell j).1
  refine ⟨hFree.add hsum, ?_⟩
  rw [integral_add hFree hsum, integral_finsetSum _ (fun j _ => (hCell j).1)]
  simp only [free, flatRateForm_integral_transverse c hy hqtrace hqdiv hptrace hpdiv hv,
    (hCell _).2, Finset.sum_const_zero, add_zero]

end QG.Scalar.Geometry.AuxiliaryPrice
