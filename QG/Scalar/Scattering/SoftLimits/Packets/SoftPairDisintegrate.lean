import QG.Scalar.Scattering.PhaseSpace.PairConservation

/-! Disintegration of the conserved pair measure over the outgoing momenta. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private abbrev shellMeasure : Measure (Shell 2) := volume.restrict pairTimelike
private abbrev totalMeasure : Measure Four := volume.restrict futureCone

private def softPairChart (z : Shell 2 × Angle) : Shell 2 × Shell 2 :=
  (boostedRestPair (total z.1) z.2, z.1)

private theorem measurable_softPairChart : Measurable softPairChart := by
  have ht : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  exact (measurable_boostedRestPair.comp
    ((ht.measurable.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_fst

private theorem onShell_nonnegative (q : Shell 2) : 0 ≤ onShell q := by
  unfold onShell legMeasure
  positivity

private theorem measurable_onShell_density :
    Measurable (fun q : Shell 2 => ENNReal.ofReal (onShell q)) := by
  unfold onShell legMeasure
  fun_prop

private theorem onShell_measure :
    shellMeasure.withDensity (fun q => ENNReal.ofReal (onShell q)) =
      ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) • pairSpectral := by
  have hw : Measurable (fun q : Shell 2 => ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  unfold pairSpectral
  rw [← withDensity_smul _ hw]
  congr 1
  funext q
  change ENNReal.ofReal (onShell q) =
    ENNReal.ofReal (((2 * Real.pi)^4)⁻¹) * ENNReal.ofReal ((2 * Real.pi)^4 * onShell q)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem pairRestConservingMeasure_eq_softPairChart :
    pairRestConservingMeasure = Measure.map softPairChart
      ((shellMeasure.withDensity fun q => ENNReal.ofReal (onShell q)).prod phaseTwo) := by
  let B : Four × Angle → Shell 2 := fun z => boostedRestPair z.1 z.2
  let ν := (totalMeasure.prod phaseTwo).prod phaseTwo
  let A : (Four × Angle) × Angle ≃ᵐ Four × (Angle × Angle) := MeasurableEquiv.prodAssoc
  let S : Four × (Angle × Angle) → Four × (Angle × Angle) := Prod.map id Prod.swap
  have hA : MeasurePreserving A ν (totalMeasure.prod (phaseTwo.prod phaseTwo)) :=
    measurePreserving_prodAssoc _ _ _
  have hS : MeasurePreserving S (totalMeasure.prod (phaseTwo.prod phaseTwo))
      (totalMeasure.prod (phaseTwo.prod phaseTwo)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have : SFinite (totalMeasure.prod phaseTwo) :=
    Measure.prod.instSFinite (μ := totalMeasure) (ν := phaseTwo)
  have hB : Measurable B := measurable_boostedRestPair
  have hW : Measurable (Prod.map B (id : Angle → Angle)) := hB.prodMap measurable_id
  have hp : ∀ᵐ z ∂ν, z.1.1 ∈ futureCone :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem isOpen_futureCone.measurableSet))
  have hEq : (pairConservationMap ∘ S ∘ A) =ᵐ[ν]
      (softPairChart ∘ Prod.map B id) := by
    filter_upwards [hp] with z hz
    change (boostedRestPair z.1.1 z.2, boostedRestPair z.1.1 z.1.2) =
      (boostedRestPair (total (boostedRestPair z.1.1 z.1.2)) z.2, boostedRestPair z.1.1 z.1.2)
    rw [total_boostedRestPair _ hz]
  rw [onShell_measure, Measure.prod_smul_left, Measure.map_smul _ measurable_softPairChart.aemeasurable,
    pairSpectral_eq_map]
  unfold pairRestConservingMeasure
  congr 1
  calc
    _ = Measure.map (pairConservationMap ∘ S ∘ A) ν := by
      have hp := hS.comp hA
      rw [← Measure.map_map measurable_pairConservationMap hp.measurable, hp.map_eq]
    _ = Measure.map (softPairChart ∘ Prod.map B id) ν := Measure.map_congr hEq
    _ = _ := by
      rw [← Measure.map_map measurable_softPairChart hW, ← Measure.map_prod_map _ _ hB measurable_id,
        Measure.map_id]

/-- Integrate a conserving pair kernel over the outgoing momenta, with only
the incoming rest angle disintegrated. -/
theorem softPair_integral {c : Constants} {x : Realized c} (p : Packets x)
    {f : Shell 2 × Shell 2 → ℂ} (hf : Integrable f (p.measure 2 2)) :
    (∫ z, f z ∂p.measure 2 2) = ∫ q in pairTimelike, (onShell q : ℂ) *
      ∫ n, f (boostedRestPair (total q) n, q) ∂phaseTwo := by
  let μ := shellMeasure.withDensity (fun q => ENNReal.ofReal (onShell q))
  have hm : p.measure 2 2 = Measure.map softPairChart (μ.prod phaseTwo) :=
    (conservation_unique (p.coarea 2 2 (by decide) (by decide))
      pairRestConservingMeasure_spec).trans pairRestConservingMeasure_eq_softPairChart
  rw [hm] at hf ⊢
  have hi : Integrable (f ∘ softPairChart) (μ.prod phaseTwo) :=
    hf.comp_measurable measurable_softPairChart
  rw [integral_map measurable_softPairChart.aemeasurable hf.aestronglyMeasurable]
  change (∫ z, (f ∘ softPairChart) z ∂μ.prod phaseTwo) = _
  rw [integral_prod _ hi]
  exact (integral_withDensity_eq_integral_toReal_smul measurable_onShell_density
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun q => ∫ n, f (boostedRestPair (total q) n, q) ∂phaseTwo)).trans
      (integral_congr_ae (Eventually.of_forall fun q => by
        simp only [ENNReal.toReal_ofReal (onShell_nonnegative q), Complex.real_smul]))

end QG.Scalar.Scattering
