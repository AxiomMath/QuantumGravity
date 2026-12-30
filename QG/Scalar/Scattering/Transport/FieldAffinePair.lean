import QG.Scalar.Scattering.Transport.FieldAffineChart
import QG.Scalar.Scattering.Products.FieldBlockCount
import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

/-! Weighted square-integrable pullbacks and fibrewise decay on affine radial charts. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass

open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint
open private fieldOrbit_integrable_phase from QG.Scalar.Scattering.Transport.FieldOrbit

set_option autoImplicit false

/-- Domination of the pushforward of the squared weight gives a square-integrable
weighted pullback, including for coefficients specified only up to null sets. -/
theorem fieldWeightedPullback_memLp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {q : X → Y} (hq : Measurable q)
    {w : X → ℂ} (hw : Measurable w)
    (hWeight : (μ.withDensity (fun x => ENNReal.ofReal (‖w x‖ ^ 2))).map q ≤ ν)
    {a : Y → ℂ} (ha : MemLp a 2 ν) :
    MemLp (fun x => w x * a (q x)) 2 μ := by
  let ρ (x : X) := ENNReal.ofReal (‖w x‖ ^ 2)
  have hρ : Measurable ρ := (hw.norm.pow_const 2).ennreal_ofReal
  let a₀ := ha.aestronglyMeasurable.mk a
  have ha₀ : Measurable a₀ := ha.aestronglyMeasurable.measurable_mk
  have haEq : a =ᵐ[ν] a₀ := ha.aestronglyMeasurable.ae_eq_mk
  have hQ : QuasiMeasurePreserving q (μ.withDensity ρ) ν :=
    ⟨hq, absolutelyContinuous_of_le hWeight⟩
  have hEq : (fun x => w x * a (q x)) =ᵐ[μ] fun x => w x * a₀ (q x) := by
    filter_upwards [(ae_withDensity_iff hρ).mp (hQ.ae haEq)] with x hx
    by_cases hwx : w x = 0
    · simp [hwx]
    · have hρx : ρ x ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hwx))).ne'
      rw [hx hρx]
  refine MemLp.ae_eq hEq.symm ?_
  have hb : Measurable (fun x => w x * a₀ (q x)) := hw.mul (ha₀.comp hq)
  apply (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable
    (hb.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).mp
  let d (y : Y) := ENNReal.ofReal (‖a₀ y‖ ^ 2)
  have hd : Measurable d := (ha₀.norm.pow_const 2).ennreal_ofReal
  have haInt := (memLp_two_iff_integrable_sq_norm ha₀.aestronglyMeasurable).mp (MemLp.ae_eq haEq ha)
  have hdFinite : (∫⁻ y, d y ∂ν) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (ha₀.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).mpr
      haInt
  apply ne_top_of_le_ne_top hdFinite
  calc
    (∫⁻ x, ENNReal.ofReal (‖w x * a₀ (q x)‖ ^ 2) ∂μ) =
        ∫⁻ x, ρ x * d (q x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ∫⁻ x, d (q x) ∂μ.withDensity ρ :=
      (lintegral_withDensity_eq_lintegral_mul μ hρ (hd.comp hq)).symm
    _ = ∫⁻ y, d y ∂(μ.withDensity ρ).map q := (lintegral_map hd hq).symm
    _ ≤ ∫⁻ y, d y ∂ν := lintegral_mono' hWeight le_rfl

/-- Along an escaping sequence of times the weighted positive cut phase has
vanishing pairing against every square-integrable test on almost every fibre. -/
theorem fieldCutPhase_affinePairing_tendsto {X : Type*} [MeasurableSpace X] {k g : ℕ}
    (μ : Measure X) [SigmaFinite μ]
    (q : X × ℝ → Shell k) (hq : Measurable q) (Ω : Set (X × ℝ)) (hΩ : MeasurableSet Ω)
    (hChart : ((μ.prod volume).restrict Ω).map q ≪ volume)
    (c : Constants) (B : Finset (Fin k)) (hB : 3 ≤ B.card)
    (hRadial : FieldRadialChart q Ω B)
    (w : X × ℝ → ℂ) (hw : Measurable w)
    (hWeight : ((μ.prod volume).withDensity (fun z => ENNReal.ofReal (‖w z‖ ^ 2))).map q ≤ volume)
    (hSupport : ∀ z ∉ Ω, w z = 0)
    {f : ℝ → Sector k} (hf : FieldCutPhase c g f)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (cocompact ℝ)) :
    ∀ᵐ x ∂μ, ∀ z : ℝ → ℂ, MemLp z 2 volume → ∀ s : Spins k,
      Tendsto (fun j => ∫ r, conj (z r) * (w (x,r) * f (t j) (q (x,r)) s)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hzero, hphase⟩ := hf
  let Ωx (x : X) : Set ℝ := {r | (x,r) ∈ Ω}
  let E (p : SignedPhasePartition k) (x : X) (r : ℝ) := signedPhaseEnergy c p (q (x,r))
  have hSection : ∀ᵐ x ∂μ, ∀ p s, MemLp (fun r => w (x,r) * a p (q (x,r)) s) 2 volume := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun s => ?_
    exact trialMemLp_section (fieldWeightedPullback_memLp hq hw hWeight (ha p s))
  have hQ : QuasiMeasurePreserving q ((μ.prod volume).restrict Ω) volume := ⟨hq, hChart⟩
  have hAgree : ∀ᵐ x ∂μ, ∀ j : ℕ, ∀ᵐ r ∂volume.restrict (Ωx x),
      f (t j) (q (x,r)) = signedPhaseSector c (t j) a (q (x,r)) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [ae_ae_of_ae_prod ((ae_restrict_iff' hΩ).mp (hQ.ae (hphase (t j))))] with x hx
    exact (ae_restrict_iff' (hΩ.preimage (measurable_const.prodMk measurable_id))).mpr hx
  have hAC : ∀ᵐ x ∂μ, ∀ p, FieldBlocks g p ∧ (∀ a ∈ p, a.1.card ≤ 2) →
      (volume.restrict (Ωx x)).map (E p x) ≪ (volume : Measure ℝ) := by
    apply ae_all_iff.mpr
    intro p
    by_cases hp : FieldBlocks g p ∧ (∀ a ∈ p, a.1.card ≤ 2)
    · exact (fieldAffineChart_phase_ac μ q hq Ω hΩ hChart c B hB p hp.1 hp.2
        hRadial).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hp h).elim
  have hTime : Tendsto (fun u : ℝ => u / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun u : ℝ => ‖u / c.hbar‖) (cocompact ℝ) atTop
    simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
    exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum
  filter_upwards [hSection, hAgree, hAC] with x hL hEq hLaw
  intro z hz s
  let σ := (volume : Measure ℝ).restrict (Ωx x)
  let A (p : SignedPhasePartition k) (r : ℝ) := conj (z r) * (w (x,r) * a p (q (x,r)) s)
  have hConj := hz.congr_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun r => (Complex.norm_conj (z r)).symm)
  have hA (p : SignedPhasePartition k) : Integrable (A p) σ :=
    (hConj.integrable_mul (hL p s)).restrict
  have hE (p : SignedPhasePartition k) : Measurable (E p x) :=
    (signedPhaseEnergy_continuous c p).measurable.comp
      (hq.comp (measurable_const.prodMk measurable_id))
  let P (p : SignedPhasePartition k) (j : ℕ) (r : ℝ) :=
    A p r * cis (-((t j / c.hbar) * E p x r))
  have hTerm (p : SignedPhasePartition k) :
      Tendsto (fun j => ∫ r, P p j r ∂σ) atTop (𝓝 0) := by
    by_cases hp : FieldBlocks g p ∧ (∀ a ∈ p, a.1.card ≤ 2)
    · exact (fieldOrbit_tendsto_of_ac (hE p) (hLaw p hp) (A p) (hA p)).comp (hTime.comp ht)
    · have hZ := hzero p hp
      simpa only [P, A, hZ, Pi.zero_apply, mul_zero, zero_mul, integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have hSum := tendsto_finsetSum (s := Finset.univ) (fun p _ => hTerm p)
  simp only [Finset.sum_const_zero] at hSum
  refine hSum.congr fun j => ?_
  let F (r : ℝ) := conj (z r) * (w (x,r) * f (t j) (q (x,r)) s)
  change (∑ p, ∫ r, P p j r ∂σ) = ∫ r, F r
  have hRestricted : (∑ p, ∫ r, P p j r ∂σ) = ∫ r, F r ∂σ := by
    rw [← integral_finsetSum Finset.univ (f := fun p r => P p j r)
      (fun p _ => fieldOrbit_integrable_phase (hE p) (hA p) (t j / c.hbar))]
    apply integral_congr_ae
    filter_upwards [hEq j] with r hr
    simp only [F, hr, signedPhaseSector, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [P, A, E, signedPhaseFactor, neg_mul]
      ring
  rw [hRestricted]
  have hΩx : MeasurableSet (Ωx x) := hΩ.preimage (measurable_const.prodMk measurable_id)
  change (∫ r in Ωx x, F r) = ∫ r, F r
  rw [← integral_indicator hΩx]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    by_cases hr : r ∈ Ωx x
    · exact indicator_of_mem hr F
    · rw [indicator_of_notMem hr]
      simp only [F, hSupport (x,r) hr, zero_mul, mul_zero]

end QG.Scalar.Scattering
