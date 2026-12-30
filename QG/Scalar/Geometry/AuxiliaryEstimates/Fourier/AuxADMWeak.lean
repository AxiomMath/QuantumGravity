import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
import QG.Scalar.Geometry.Dirichlet.FlatTransverse
import QG.Scalar.Geometry.Dirichlet.VariationOrbit

/-! The absolute Fourier weak equation and the flat TT cancellation
give the phasewise first variation once the value and flux traces are
identified with the physical ADM coefficients. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1300000

theorem baseDensityRates_add_aux {c : Constants} {y : Amp} {a : Aux}
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f) (x : Space3) :
    baseDensityRates c y a x =
      (baseDensityRates c y 0 x).shiftBy (ratesOfJet (auxiliaryJetAt a x)) 1 := by
  have hzero : ∀ f ∈ auxFields (0 : Aux), DifferentiableAt ℝ f x :=
    fun f hf => ((compactVariation_zero f hf).2 1).differentiable one_ne_zero x
  have hmetric (i j : Axis) :
      DifferentiableAt ℝ (fun r => (Energy.data y).metric c (Energy.potentials 0) r i j) x := by
    have he : (fun r => (Energy.data y).metric c (Energy.potentials 0) r i j) =
        fun r => kr i j + c.kappa * position y (tt i j) r := by
      funext r
      rw [Energy.metric_data]
      simp [spatialMetric, Matrix.of_apply]
    rw [he]
    exact ((Energy.position_smooth hy (tt i j)).differentiable (by decide) x).const_mul _ |>.const_add _
  have h := densityRates_affine c (Energy.data y) 0 a 1 x hzero
    (fun f hf => (ha f hf).differentiable one_ne_zero x) hmetric
  simpa only [one_smul, zero_add, ← ratesOfJet_at, baseDensityRates] using h

private theorem flatRateForm_shiftBy (c : Constants) (D E : DensityRates) (v : AuxiliaryJetSpace) :
    flatRateForm c (D.shiftBy E 1) (ratesOfJet v) =
      flatRateForm c D (ratesOfJet v) + flatRateForm c E (ratesOfJet v) := by
  simp only [flatRateForm_expand, DensityRates.entry_shiftBy, one_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- Exact phasewise auxiliary first variation from measured Fourier
densities. The trace premises specify the identification with the
physical ADM coefficients independently of the weak Green identity. -/
theorem phasewise_weakVariation_of_traces {c : Constants} {Q : ℝ} (t : ℝ)
    {b : AuxiliarySlot → ModeDensity} {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (h : ∀ j l, b j l =ᵐ[volume] residualInverseModes c Q G F j l)
    {y : Amp} {a v : Aux} (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f)
    (hv : QG.ScalarModel.variation v)
    (hqtrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hqdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0)
    (hptrace : ∀ x, ∑ i, velocity y (tt i i) x = 0)
    (hpdiv : ∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0)
    (hdet : ∀ x, 0 < (baseDensityValues c y a x).metric.det)
    (hFree : Integrable (fun x => flatRateForm c (baseDensityRates c y 0 x)
      (ratesOfJet (auxiliaryJetAt v x))))
    (hValue : ∀ j x, (evalMode Q (G j) t x).re =
      valueSource c (baseDensityValues c y a x) (baseDensityRates c y a x) (baseDensityRates c y a x) j)
    (hFlux : ∀ i j x, (evalMode Q ((flatFluxModes c Q b + F) i j) t x).re =
      physicalVacuumFlux c a x i j + fluxSource c (baseDensityValues c y a x) (baseDensityRates c y a x) (j,i))
    (hF : ∀ i j l, Measurable ((flatFluxModes c Q b + F) i j l))
    (hInt : ∀ i j, Integrable (fun p : PhaseFrequency => (flatFluxModes c Q b + F) i j p.1 p.2)
      phaseFrequencyMeasure)
    (hMom : ∀ i j, Integrable (fun p : PhaseFrequency =>
      ‖phaseFrequency Q p‖ * ‖(flatFluxModes c Q b + F) i j p.1 p.2‖) phaseFrequencyMeasure) :
    weakVariation c y a v = 0 := by
  let cell (j : AuxiliarySlot) (x : Space3) :=
    auxiliarySlot v j x * (evalMode Q (G j) t x).re +
    ∑ i, partialD (auxiliarySlot v j) i x * (evalMode Q ((flatFluxModes c Q b + F) i j) t x).re
  have hCell (j : AuxiliarySlot) : Integrable (cell j) ∧ (∫ x, cell j x) = 0 :=
    phasewise_fixedPoint_weakFlux t h j ((hv _ (auxiliarySlot_mem v j)).2 1)
      (hv _ (auxiliarySlot_mem v j)).1 (fun i l => hF i j l) (fun i => hInt i j) (fun i => hMom i j)
  let free (x : Space3) := flatRateForm c (baseDensityRates c y 0 x) (ratesOfJet (auxiliaryJetAt v x))
  have hPoint (x : Space3) :
      fderiv ℝ (densityAtJet c (baseDensityValues c y a x) (baseDensityRates c y a x)) 0
          (auxiliaryJetAt v x) = free x + ∑ j, cell j x := by
    let H := baseDensityValues c y a x
    let D := baseDensityRates c y a x
    let J := auxiliaryJetAt v x
    have hs := residual_sources c H D J (hdet x)
    have hflat : flatRateForm c D (ratesOfJet J) =
        free x + ∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * partialD (auxiliarySlot v j) i x := by
      dsimp only [D, J, free]
      rw [baseDensityRates_add_aux hy ha, flatRateForm_shiftBy, flatRateForm_physicalVacuumFlux]
    rw [hflat] at hs
    change _ - _ = (∑ j, _ * auxiliarySlot v j x) +
      ∑ p : AuxiliarySlot × Axis, _ * partialD (auxiliarySlot v p.1) p.2 x at hs
    rw [Fintype.sum_prod_type (fun p : AuxiliarySlot × Axis =>
      fluxSource c H D p * partialD (auxiliarySlot v p.1) p.2 x)] at hs
    have hc : (∑ j, cell j x) =
        (∑ j, valueSource c H D D j * auxiliarySlot v j x) +
        (∑ j : AuxiliarySlot, ∑ i : Axis, physicalVacuumFlux c a x i j * partialD (auxiliarySlot v j) i x) +
        ∑ j : AuxiliarySlot, ∑ i : Axis, fluxSource c H D (j,i) * partialD (auxiliarySlot v j) i x := by
      dsimp only [cell, H, D]
      simp_rw [hValue, hFlux, mul_add, Finset.sum_add_distrib]
      simp only [mul_comm, add_assoc]
    rw [hc]
    exact (sub_eq_iff_eq_add.mp hs).trans (by ring)
  unfold weakVariation
  simp_rw [hPoint]
  rw [integral_add hFree (integrable_finsetSum _ fun j _ => (hCell j).1),
    integral_finsetSum _ (fun j _ => (hCell j).1)]
  rw [flatRateForm_integral_transverse c hy hqtrace hqdiv hptrace hpdiv hv]
  simp only [(hCell _).2, Finset.sum_const_zero, add_zero]

/-- The flat part of the ADM variation is identified by the reconstructed
auxiliary gradients. The remaining trace data are precisely the nonlinear
value and flux loads. -/
theorem phasewise_graphWeakVariation_of_residualTraces {s : ℕ} (hs : 1 ≤ s)
    {c : Constants} {Q : ℝ} (t : ℝ) {z : AuxiliaryModeGraph Q}
    (hz : z ∈ RealAuxiliaryModeGraph s Q)
    {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q G F j l)
    {y : Amp} {v : Aux} (hy : SmoothEnergy y) (hv : QG.ScalarModel.variation v)
    (hqtrace : ∀ k x, ∑ i, partialD (position y (tt i i)) k x = 0)
    (hqdiv : ∀ j x, ∑ i, partialD (position y (tt i j)) i x = 0)
    (hptrace : ∀ x, ∑ i, velocity y (tt i i) x = 0)
    (hpdiv : ∀ j x, ∑ i, partialD (velocity y (tt i j)) i x = 0)
    (hFree : Integrable (fun x => flatRateForm c (baseDensityRates c y 0 x)
      (ratesOfJet (auxiliaryJetAt v x))))
    (hF : ∀ i j l, Measurable (F i j l))
    (hMass : modeSourceNorm s 1 (fluxSourceMass F) < ∞) :
    let a := reconstructedAux Q (fun j => graphDensity s (z j)) t
    (∀ x, 0 < (baseDensityValues c y a x).metric.det) →
    (∀ j x, (evalMode Q (G j) t x).re =
      valueSource c (baseDensityValues c y a x) (baseDensityRates c y a x) (baseDensityRates c y a x) j) →
    (∀ i j x, (evalMode Q (F i j) t x).re =
      fluxSource c (baseDensityValues c y a x) (baseDensityRates c y a x) (j,i)) →
    weakVariation c y a v = 0 := by
  let b := fun j => graphDensity s (z j)
  let a := reconstructedAux Q b t
  dsimp only
  intro hdet hValue hFlux
  have ha : ∀ f ∈ auxFields a, ContDiff ℝ 1 f := by
    intro f hf
    simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_ofFn',
      Set.mem_range, or_false] at hf
    rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact reconstructedAux_graph_slot_contDiff Q t hs z (false, none)
    · exact reconstructedAux_graph_slot_contDiff Q t hs z (true, none)
    · exact reconstructedAux_graph_slot_contDiff Q t hs z (false, some i)
    · exact reconstructedAux_graph_slot_contDiff Q t hs z (true, some i)
  have hm₀ (i j) := flatFluxModes_graph_mass s c z i j
  have hm₁ (i j) := (modeSourceNorm_fluxMode_le hF i j).trans_lt hMass
  have hm (i j) : modeSourceNorm s 1 ((flatFluxModes c Q b + F) i j) < ∞ :=
    (modeSourceNorm_add_le s le_rfl _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨(hm₀ i j).2, hm₁ i j⟩)
  have hfm (i j l) : Measurable ((flatFluxModes c Q b + F) i j l) :=
    ((hm₀ i j).1 l).add (hF i j l)
  refine phasewise_weakVariation_of_traces t h hy ha hv hqtrace hqdiv hptrace hpdiv hdet hFree
    hValue ?_ hfm (fun i j => phaseFrequencyIntegrable_of_modeNorm (hfm i j) (hm i j))
    (fun i j => phaseFrequency_firstMoment Q (hfm i j) ((modeSourceNorm_order_mono hs 1 _).trans_lt (hm i j)))
  intro i j x
  let f := fun l k => flatFluxModes c Q b i j l k
  let g := F i j
  let fields : Fin 2 → ModeDensity := ![f, g]
  have hfields (m : Fin 2) (l : ℤ) : AEStronglyMeasurable (fields m l) volume := by
    fin_cases m
    · exact ((hm₀ i j).1 l).aestronglyMeasurable
    · exact (hF i j l).aestronglyMeasurable
  have hfieldsMass (m : Fin 2) : modeSourceNorm s 1 (fields m) < ∞ := by
    fin_cases m
    · exact (hm₀ i j).2
    · exact hm₁ i j
  have hsum : evalMode Q (f + g) t x = evalMode Q f t x + evalMode Q g t x := by
    simpa only [fields, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      evalMode_sum fields Q t x hfields hfieldsMass
  change (evalMode Q (f+g) t x).re = _
  rw [hsum, Complex.add_re, evalMode_flatFluxModes_physical Q t hs hz c x i j, hFlux i j x]

end QG.Scalar.Geometry.AuxiliaryPrice
