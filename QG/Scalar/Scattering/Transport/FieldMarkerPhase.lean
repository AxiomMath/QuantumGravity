import QG.Scalar.Scattering.Products.FieldBlockCount
import QG.Scalar.Scattering.Delay.FieldSpatialPhase
import QG.Scalar.Scattering.Transport.FieldJointFibrePhase
import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

/-! Decay of the positive cut phase in the relative momenta of a marker. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellFrame Canonical.LogMass

open private trialSpatialChart_quasi trialJacobian_pos
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
open private fieldOrbit_integrable_phase from QG.Scalar.Scattering.Transport.FieldOrbit

set_option autoImplicit false

private theorem fieldMarkerPhase_joint (c : Constants) {g m n : ℕ}
    (hm : 2 ≤ m) {π : SignedPhasePartition (m+1+n)}
    (hπ : FieldBlocks g π) (hcard : ∀ a ∈ π, a.1.card ≤ 2) (w : Shell n) :
    (volume : Measure (Shell (m+1))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
      (volume : Measure Space3).prod (volume : Measure ℝ) := by
  obtain ⟨X, ⟨hX, hi⟩, _⟩ := hπ.1.2.1 ((0 : Fin (m+1)).castAdd n)
  have hNotAll : ¬ ∀ j : Fin (m+1), j.castAdd n ∈ X.1 := by
    intro hall
    have hsub : (Finset.univ : Finset (Fin (m+1))).map (Fin.castAddEmb n) ⊆ X.1 := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
      exact hall j
    have hle := (Finset.card_le_card hsub).trans (hcard X hX)
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨j, hj⟩ := not_forall.mp hNotAll
  obtain ⟨Y, ⟨hY, hj'⟩, _⟩ := hπ.1.2.1 (j.castAdd n)
  have hne : X.1 ≠ Y.1 := fun h => hj (h.symm ▸ hj')
  have hPosX : (X.1, false) ∈ π := by simpa only [← hπ.2.1 X hX, Prod.eta] using hX
  have hPosY : (Y.1, false) ∈ π := by simpa only [← hπ.2.1 Y hY, Prod.eta] using hY
  exact fieldSpatialPhase_ac c hπ hPosX hPosY hne 0 j hi hj' w

private def fieldMarkerChart (c : Constants) (m n : ℕ)
    (z : (Shell n × Space3) × Shell m) : Shell (m+1+n) :=
  Fin.append (atSpatial c z.1.2 z.2) z.1.1

private theorem fieldMarkerChart_measurePreserving (c : Constants) (m n : ℕ) :
    MeasurePreserving (fieldMarkerChart c m n)
      (ENNReal.ofReal ((c.hbar ^ 3)⁻¹) •
        (((volume : Measure (Shell n)).prod (volume : Measure Space3)).prod
          (volume : Measure (Shell m)))) volume := by
  let ω := (volume : Measure (Shell n))
  let ν := (volume : Measure Space3)
  let μ := (volume : Measure (Shell m))
  let κ := ENNReal.ofReal ((c.hbar ^ 3)⁻¹)
  let rearrange (z : (Shell n × Space3) × Shell m) := ((z.1.2, z.2), z.1.1)
  have hRearrange : MeasurePreserving rearrange ((ω.prod ν).prod μ) ((ν.prod μ).prod ω) :=
    measurePreserving_swap.comp (measurePreserving_prodAssoc ω ν μ)
  have hRearrange' :
      MeasurePreserving rearrange (κ • ((ω.prod ν).prod μ)) ((trialSpatialMeasure c).prod μ |>.prod ω) := by
    rw [trialSpatialMeasure, prod_smul_left, prod_smul_left]
    exact ⟨hRearrange.measurable, by
      rw [Measure.map_smul κ hRearrange.measurable.aemeasurable, hRearrange.map_eq]⟩
  have hAppend := fin_append_volume_preserving (V := Space3) (m+1) n
  rw [Measure.volume_eq_prod] at hAppend
  exact hAppend.comp (((trialSpatialChart_measurePreserving c m).prod
    (MeasurePreserving.id ω)).comp hRearrange')

/-- For almost every spectator configuration and fixed physical spatial total,
the relative momenta of three or more marker legs have an absolutely continuous
frequency law under any positive cut partition. -/
theorem fieldMarkerPhase_ac (c : Constants) {g m n : ℕ}
    (hm : 2 ≤ m) {π : SignedPhasePartition (m+1+n)}
    (hπ : FieldBlocks g π) (hcard : ∀ a ∈ π, a.1.card ≤ 2) :
    ∀ᵐ b : Shell n × Space3 ∂(volume : Measure (Shell n)).prod (volume : Measure Space3),
      (volume : Measure (Shell m)).map
        (fun u => signedPhaseEnergy c π (Fin.append (atSpatial c b.2 u) b.1)) ≪
        (volume : Measure ℝ) := by
  let ω := (volume : Measure (Shell n))
  let ν := (volume : Measure Space3)
  let μ := (volume : Measure (Shell m))
  let E (z : (Shell n × Space3) × Shell m) := signedPhaseEnergy c π (fieldMarkerChart c m n z)
  have hE : Measurable E := (signedPhaseEnergy_continuous c π).measurable.comp
    (fieldMarkerChart_measurePreserving c m n).measurable
  have hJoint (w : Shell n) : (ν.prod μ).map
      (fun z => (z.1, E ((w,z.1),z.2))) ≪ ν.prod (volume : Measure ℝ) := by
    let C (z : Space3 × Shell m) := c.hbar • atSpatial c z.1 z.2
    let J (u : Shell (m+1)) :=
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))
    have hC : QuasiMeasurePreserving C (ν.prod μ) volume :=
      (quasiMeasurePreserving_smul (volume : Measure (Shell (m+1))) c.quantum.ne').comp
        (trialSpatialChart_quasi c m)
    have hTotal : Measurable (fun u : Shell (m+1) => (total u).2) := by
      unfold total nullVec
      fun_prop
    have hJ : Measurable J := hTotal.prodMk ((signedPhaseEnergy_continuous c π).measurable.comp
      ((fin_append_volume_preserving (V := Space3) (m+1) n).measurable.comp
        ((measurable_const_smul _).prodMk measurable_const)))
    have hJC : J ∘ C = fun z => (z.1, E ((w,z.1),z.2)) := by
      funext z
      refine Prod.ext (total_atSpatial c z.1 z.2) ?_
      change signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • (c.hbar • atSpatial c z.1 z.2)) w) =
        signedPhaseEnergy c π (Fin.append (atSpatial c z.1 z.2) w)
      rw [inv_smul_smul₀ c.quantum.ne']
    have h := (hC.absolutelyContinuous.map hJ).trans (fieldMarkerPhase_joint c hm hπ hcard w)
    rwa [Measure.map_map hJ hC.measurable, hJC] at h
  have h := fieldJointFibrePhase_ac ω ν μ MeasurableSet.univ hE
    (fun w => by rw [restrict_univ]; exact hJoint w)
  simpa only [mem_univ, ofPred_true, restrict_univ, E, fieldMarkerChart] using h

/-- Along any fixed sequence escaping compact time intervals, an arbitrary
square-integrable relative marker column has vanishing pairing with the
actual cut phase for almost every spectator configuration and marker total. -/
theorem fieldCutPhase_markerPairing_tendsto (c : Constants) {g m n : ℕ}
    (hm : 2 ≤ m) {f : ℝ → Sector (m+1+n)} (hf : FieldCutPhase c g f)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (cocompact ℝ)) :
    ∀ᵐ b : Shell n × Space3 ∂(volume : Measure (Shell n)).prod (volume : Measure Space3),
      ∀ z : Shell m → ℂ, MemLp z 2 volume → ∀ s : Spins (m+1+n),
        Tendsto (fun r => ∫ u, conj (z u) * f (t r) (Fin.append (atSpatial c b.2 u) b.1) s)
          atTop (𝓝 0) := by
  obtain ⟨a, ha, hzero, hphase⟩ := hf
  let μ := (volume : Measure (Shell m))
  let σ := (volume : Measure (Shell n)).prod (volume : Measure Space3)
  let κ := ENNReal.ofReal ((c.hbar ^ 3)⁻¹)
  let C := fieldMarkerChart c m n
  let E (p : SignedPhasePartition (m+1+n)) (b : Shell n × Space3) (u : Shell m) :=
    signedPhaseEnergy c p (C (b,u))
  have hκ : κ ≠ 0 := (ENNReal.ofReal_pos.mpr (trialJacobian_pos c)).ne'
  have hκ' : κ ≠ ∞ := ENNReal.ofReal_ne_top
  have hC : MeasurePreserving C (κ • σ.prod μ) volume := fieldMarkerChart_measurePreserving c m n
  have hCQ : QuasiMeasurePreserving C (σ.prod μ) volume :=
    hC.quasiMeasurePreserving.mono (Measure.absolutelyContinuous_smul hκ) (.refl _)
  have hE (p : SignedPhasePartition (m+1+n)) (b : Shell n × Space3) : Measurable (E p b) :=
    (signedPhaseEnergy_continuous c p).measurable.comp
      (hC.measurable.comp (measurable_const.prodMk measurable_id))
  have hsection : ∀ᵐ b ∂σ, ∀ p s, MemLp (fun u => a p (C (b,u)) s) 2 μ := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun s => ?_
    have h := ((ha p s).comp_measurePreserving hC).smul_measure
      (c := κ⁻¹) (ENNReal.inv_ne_top.mpr hκ)
    change MemLp (fun z => a p (C z) s) 2 (κ⁻¹ • (κ • σ.prod μ)) at h
    have h' : MemLp (fun z => a p (C z) s) 2 (σ.prod μ) := by
      simpa only [smul_smul, ENNReal.inv_mul_cancel hκ hκ', one_smul] using h
    exact trialMemLp_section h'
  have hAgree : ∀ᵐ b ∂σ, ∀ r : ℕ, ∀ᵐ u ∂μ,
      f (t r) (C (b,u)) = signedPhaseSector c (t r) a (C (b,u)) := by
    exact ae_all_iff.mpr fun r => ae_ae_of_ae_prod (hCQ.ae (hphase (t r)))
  have hAC : ∀ᵐ b ∂σ, ∀ p, FieldBlocks g p ∧ (∀ x ∈ p, x.1.card ≤ 2) →
      μ.map (E p b) ≪ (volume : Measure ℝ) := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp : FieldBlocks g p ∧ (∀ x ∈ p, x.1.card ≤ 2)
    · exact (fieldMarkerPhase_ac c hm hp.1 hp.2).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hp h).elim
  have htime : Tendsto (fun t : ℝ => t / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun t : ℝ => ‖t / c.hbar‖) (cocompact ℝ) atTop
    simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
    exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum
  filter_upwards [hsection, hAgree, hAC] with b hL hEq hLaw
  intro z hz s
  let A (p : SignedPhasePartition (m+1+n)) (u : Shell m) := conj (z u) * a p (C (b,u)) s
  have hA (p : SignedPhasePartition (m+1+n)) : Integrable (A p) μ := by
    have hConj := hz.congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun u => (Complex.norm_conj (z u)).symm)
    exact hConj.integrable_mul (hL p s)
  let P (p : SignedPhasePartition (m+1+n)) (r : ℕ) (u : Shell m) :=
    A p u * cis (-((t r / c.hbar) * E p b u))
  have hTerm (p : SignedPhasePartition (m+1+n)) :
      Tendsto (fun r => ∫ u, P p r u ∂μ) atTop (𝓝 0) := by
    by_cases hp : FieldBlocks g p ∧ (∀ x ∈ p, x.1.card ≤ 2)
    · exact (fieldOrbit_tendsto_of_ac (hE p b) (hLaw p hp) (A p) (hA p)).comp (htime.comp ht)
    · have hZ := hzero p hp
      simpa only [P, A, hZ, Pi.zero_apply, mul_zero, zero_mul, integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have hSum := tendsto_finsetSum (s := Finset.univ) (fun p _ => hTerm p)
  simp only [Finset.sum_const_zero] at hSum
  refine hSum.congr fun r => ?_
  change (∑ p, ∫ u, P p r u ∂μ) = ∫ u, conj (z u) * f (t r) (C (b,u)) s ∂μ
  rw [← integral_finsetSum Finset.univ (f := fun p u => P p r u)
    (fun p _ => fieldOrbit_integrable_phase (hE p b) (hA p) (t r / c.hbar))]
  apply integral_congr_ae
  filter_upwards [hEq r] with u hu
  rw [hu]
  simp only [signedPhaseSector, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by
    simp only [P, A, E, signedPhaseFactor, neg_mul]
    ring

end QG.Scalar.Scattering
