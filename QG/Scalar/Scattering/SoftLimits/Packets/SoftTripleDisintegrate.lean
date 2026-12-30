import QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea

/-! Disintegration of the conserving mixed measure over the physical
outgoing triple. Only the incident rest angle remains to be integrated. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private abbrev softTripleMeasure : Measure (Shell 3) :=
  volume.withDensity (fun q => ENNReal.ofReal (onShell q))

private def softTripleChart (z : Shell 3 × Angle) : Shell 2 × Shell 3 :=
  (boostedRestPair (total z.1) z.2,z.1)

private theorem softTripleChart_measurable : Measurable softTripleChart := by
  have ht : Continuous (total (n := 3)) := by unfold total nullVec; fun_prop
  exact (measurable_boostedRestPair.comp
    ((ht.measurable.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_fst

private theorem softTriple_density :
    softTripleMeasure = conservingNormalization • occupationSpectralMeasure 1 := by
  have hw : Measurable (fun q : Shell 3 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  unfold softTripleMeasure occupationSpectralMeasure
  rw [← withDensity_smul _ hw]
  congr 1
  funext q
  change ENNReal.ofReal (onShell q) =
    ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem softTripleChart_preserving {c : Constants} {x : Realized c} (p : Packets x) :
    MeasurePreserving softTripleChart (softTripleMeasure.prod phaseTwo) (p.measure 2 3) := by
  let X := restTotalMeasure 1
  let Y := restShapeVolume 1
  let ν := (X.prod Y).prod phaseTwo
  let A : (Four × RestShapes 1) × Angle ≃ᵐ Four × (RestShapes 1 × Angle) :=
    MeasurableEquiv.prodAssoc
  let S : Four × (RestShapes 1 × Angle) → Four × (Angle × RestShapes 1) := Prod.map id Prod.swap
  have hA : MeasurePreserving A ν (X.prod (Y.prod phaseTwo)) := measurePreserving_prodAssoc _ _ _
  have hS : MeasurePreserving S (X.prod (Y.prod phaseTwo)) (X.prod (phaseTwo.prod Y)) :=
    (MeasurePreserving.id X).prod Measure.measurePreserving_swap
  have hT : ∀ᵐ P ∂X, P ∈ futureCone :=
    (ae_restrict_mem isOpen_futureCone.measurableSet).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  have hp : ∀ᵐ z ∂ν, z.1.1 ∈ futureCone :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hT)
  let B : Four × RestShapes 1 → Shell 3 := restShellAt
  have hB : Measurable B := measurable_restShellAt 1
  have hW : Measurable (Prod.map B (id : Angle → Angle)) := hB.prodMap measurable_id
  have he : (markedRestPairTripleMap ∘ S ∘ A) =ᵐ[ν] (softTripleChart ∘ Prod.map B id) := by
    filter_upwards [hp] with z hz
    change (boostedRestPair z.1.1 z.2, restShellAt z.1) =
      (boostedRestPair (total (restShellAt z.1)) z.2, restShellAt z.1)
    rw [total_restShellAt hz]
  refine ⟨softTripleChart_measurable,?_⟩
  rw [softTriple_density, Measure.prod_smul_left,
    Measure.map_smul _ softTripleChart_measurable.aemeasurable,
    occupationSpectralMeasure_eq_map_rest, packets_measure_eq_markedRestPairTripleMap]
  congr 1
  symm
  calc
    _ = Measure.map (markedRestPairTripleMap ∘ S ∘ A) ν := by
      have h := hS.comp hA
      rw [← Measure.map_map measurable_markedRestPairTripleMap h.measurable, h.map_eq]
    _ = Measure.map (softTripleChart ∘ Prod.map B id) ν := Measure.map_congr he
    _ = _ := by
      rw [← Measure.map_map softTripleChart_measurable hW,
        ← Measure.map_prod_map _ _ hB measurable_id, Measure.map_id]

/-- The angular formula includes the phase density on all outgoing legs.
No boundary excision or extra factor remains in this chart. -/
theorem softTriple_integral {c : Constants} {x : Realized c} (p : Packets x)
    {f : Shell 2 × Shell 3 → ℂ} (hf : Integrable f (p.measure 2 3)) :
    (∫ z, f z ∂p.measure 2 3) = ∫ q, (onShell q : ℂ) *
      ∫ n, f (boostedRestPair (total q) n, q) ∂phaseTwo := by
  have h := softTripleChart_preserving p
  have hi := h.integrable_comp_of_integrable hf
  have hm : Measurable (fun q : Shell 3 => ENNReal.ofReal (onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  have hn (q : Shell 3) : 0 ≤ onShell q := by unfold onShell legMeasure; positivity
  rw [← h.map_eq] at hf ⊢
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ z, (f ∘ softTripleChart) z ∂softTripleMeasure.prod phaseTwo) = _
  rw [integral_prod _ hi]
  exact (integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun q => ∫ n, f (boostedRestPair (total q) n, q) ∂phaseTwo)).trans
      (integral_congr_ae (Eventually.of_forall fun q => by
        simp only [ENNReal.toReal_ofReal (hn q), Complex.real_smul]))

end QG.Scalar.Scattering
