import QG.Scalar.Scattering.SoftLimits.Packets.SoftTripleDisintegrate
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormedPair
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals
import QG.Canonical.RadialForms

/-! An outgoing action on ordered triples, with absolute integrability
for arbitrary tests on a compact regular patch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialForms
open private softTripleMeasure softTripleChart softTripleChart_preserving
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftTripleDisintegrate

attribute [local instance] pairSpectralMeasureFiniteMeasure

variable {Q : Set (Shell 3)} {v : Sector 3} {B : KernelRS 2 3} {u : Sector 2}

private theorem softTriple_integrable_test (hQ : IsCompact Q) (hm : ∀ q ∈ Q, massShell q)
    (hv : supported Q v) (j : Spins 3) :
    Integrable (fun q => ‖v q j‖) softTripleMeasure := by
  have hw : Measurable (fun q : Shell 3 => ENNReal.ofReal (onShell q)) := by
    unfold onShell legMeasure
    fun_prop
  have hc : ContinuousOn onShell Q :=
    fun q hq => (onShell_continuousAt (hm q hq)).continuousWithinAt
  obtain ⟨C,hC⟩ := hQ.bddAbove_image hc
  have hL : MemLp (Q.indicator onShell) 2 volume := by
    rw [memLp_indicator_iff_restrict hQ.measurableSet.nullMeasurableSet]
    let : IsFiniteMeasure (volume.restrict Q) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hQ.measure_lt_top⟩
    refine MemLp.of_bound (hc.aestronglyMeasurable hQ.measurableSet) C ?_
    filter_upwards [ae_restrict_mem hQ.measurableSet] with q hq
    rw [Real.norm_of_nonneg (onShell_nonneg q)]
    exact hC (mem_image_of_mem _ hq)
  rw [softTripleMeasure, integrable_withDensity_iff hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((hv.1.1 j).norm.integrable_mul hL).congr ?_
  filter_upwards [hv.2] with q hq
  rw [ENNReal.toReal_ofReal (onShell_nonneg q)]
  by_cases h : q ∈ Q
  · rw [Pi.mul_apply,indicator_of_mem h]
  · simp [hq h]

/-- The physical incoming spin sum at a given outgoing triple and angle. -/
def softTripleSum (B : KernelRS 2 3) (u : Sector 2) (q : Shell 3) (j : Spins 3) (θ : Angle) : ℂ :=
  let p := boostedRestPair (total q) θ
  ∑ i, B p q i j * u p i

def softTripleImage (B : KernelRS 2 3) (u : Sector 2) : Sector 3 :=
  fun q j => ∫ θ, softTripleSum B u q j θ ∂phaseTwo

/-- The actual conserving entry acts by the incoming angular average.
The test need only belong to the ordered L² space on the patch. -/
theorem softTriple_action {c : Constants} {x : Realized c} (p : Packets x)
    (hQ : IsCompact Q) (hm : ∀ q ∈ Q, massShell q) (hv : supported Q v)
    (hB : ∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j))
    (hu : ∀ i, Measurable (fun q => u q i)) {C : ℝ}
    (hbound : ∀ q ∈ Q, ∀ j θ, ‖softTripleSum B u q j θ‖ ≤ C) :
    readable p B u v ∧ entry p B u v = softRead v (softTripleImage B u) := by
  let K (j : Spins 3) (z : Shell 2 × Shell 3) := ∑ i, B z.1 z.2 i j * u z.1 i
  let F (j : Spins 3) (z : Shell 2 × Shell 3) := conj (v z.2 j) * K j z
  have hK (j) : Measurable (K j) :=
    Finset.measurable_sum _ fun i _ => (hB i j).mul ((hu i).comp measurable_fst)
  have hcon (z) : contraction B u v z = ∑ j, F j z := by
    simp only [F,K,contraction,Finset.mul_sum,← mul_assoc]
    exact Finset.sum_comm
  have hμ := p.coarea 2 3 (by decide) (by decide)
  have hπ := (ae_shell_projections hμ (local_marginals hμ)).2
  have hchart := softTripleChart_preserving p
  have hI (j) : Integrable (F j) (p.measure 2 3) := by
    have hF : AEStronglyMeasurable (F j) (p.measure 2 3) :=
      ((hv.1.1 j).aestronglyMeasurable.comp_quasiMeasurePreserving hπ).star.mul
        (hK j).aestronglyMeasurable
    have hF' := hF.comp_quasiMeasurePreserving hchart.quasiMeasurePreserving
    rw [← hchart.map_eq] at hF ⊢
    apply (integrable_map_measure hF hchart.measurable.aemeasurable).mpr
    refine (((softTriple_integrable_test hQ hm hv j).mul_const C).comp_fst phaseTwo).mono'
      hF' ?_
    have hq := hv.2.filter_mono (withDensity_absolutelyContinuous volume
      (fun q => ENNReal.ofReal (onShell q))).ae_le
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq] with z hz
    change ‖conj (v z.1 j) * softTripleSum B u z.1 j z.2‖ ≤ ‖v z.1 j‖ * C
    by_cases h : z.1 ∈ Q
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hbound _ h _ _) (norm_nonneg _)
    · simp [hz h]
  have hi : Integrable (contraction B u v) (p.measure 2 3) := by
    simp_rw [show contraction B u v = fun z => ∑ j, F j z from funext hcon]
    exact integrable_finsetSum _ fun j _ => hI j
  refine ⟨hi,?_⟩
  rw [entry, softTriple_integral p hi, softRead]
  apply integral_congr_ae
  filter_upwards [hv.2] with q hq
  by_cases h : q ∈ Q
  · have hj (j) : Integrable (fun θ => conj (v q j) * softTripleSum B u q j θ) phaseTwo := by
      have hmap : Measurable (fun θ => (boostedRestPair (total q) θ,q)) :=
        measurable_boostedRestPair.of_uncurry_left.prodMk measurable_const
      exact ((integrable_const C).mono' ((hK j).comp hmap).aestronglyMeasurable
        (ae_of_all _ (hbound q h j))).const_mul _
    simp_rw [hcon]
    change (onShell q : ℂ) * (∫ θ, ∑ j, conj (v q j) * softTripleSum B u q j θ ∂phaseTwo) = _
    rw [integral_finsetSum _ fun j _ => hj j]
    simp only [softTripleImage, integral_const_mul]
  · simp [contraction, hq h]

end QG.Scalar.Scattering
