import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentChart
import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentNet

/-! On a compact timelike output cut, vanishing of fixed angular
moments suffices for strong convergence after the quartic contraction. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private momentFinite_swap momentFinite_preserving momentFinite_integrable
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentFinite
open private moment_memLp_section from QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentCommute

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

variable {Q : Set (Shell 2)} {c : Constants}

def softMomentKernel (d : Canonical.ActiveBands.Data) (c : Constants) (l : ℕ)
    (Q : Set (Shell 2)) : KernelRS 2 2 :=
  fun p q i j => if q ∈ Q then softQuarticBand d c l p q i j else 0

private theorem softMoment_section {P : (Space3 × Angle) × ℝ → Prop}
    (h : ∀ᵐ z ∂softMomentMeasure, P z) :
    ∀ᵐ z ∂softMomentMeasure, ∀ᵐ θ ∂phaseTwo, P ((z.1.1,θ),z.2) := by
  have h' := (momentFinite_preserving.symm momentFinite_swap).quasiMeasurePreserving.ae h
  exact momentFinite_preserving.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod h'))

private theorem softMoment_section_mem (f : SoftMomentL2) :
    ∀ᵐ z ∂softMomentMeasure, MemLp (fun θ => f ((z.1.1,θ),z.2)) 2 phaseTwo := by
  have h := (Lp.memLp f).comp_measurePreserving (momentFinite_preserving.symm momentFinite_swap)
  exact momentFinite_preserving.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae (moment_memLp_section h))

private def softMomentRow (d : Canonical.ActiveBands.Data) (c : Constants) (l : ℕ)
    (Q : Set (Shell 2)) (ϑ : Cutoff) (i j b : Spins 2) (z : (Space3 × Angle) × ℝ) (θ : Angle) :=
  if softMomentPair ϑ z ∈ Q then softMomentWeight d c l i j b (softMomentPair ϑ z) θ else 0

private theorem softMoment_row {f : ℕ → SoftMomentL2} (hm : SoftMomentDecay f)
    {q : (Space3 × Angle) × ℝ → Shell 2} (hq : Measurable q) (hQ : MeasurableSet Q)
    {K : Shell 2 → Angle → ℂ} (hK : Measurable (Function.uncurry K))
    (hk : (∃ C ≥ (0:ℝ), ∀ p ∈ Q, ∀ θ, ‖K p θ‖ ≤ C) ∧
      ∀ ε > (0:ℝ), ∃ G : Finset (Angle → ℂ),
        (∀ g ∈ G, Measurable g ∧ ∃ C : ℝ, ∀ θ, ‖g θ‖ ≤ C) ∧
        ∀ p ∈ Q, ∃ g ∈ G, ∀ θ, ‖K p θ - g θ‖ ≤ ε) :
    ∃ r : ℕ → SoftMomentL2, Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ z ∂softMomentMeasure,
        let g := fun θ => (if q z ∈ Q then K (q z) θ else 0) * f n ((z.1.1,θ),z.2)
        Integrable g phaseTwo ∧ r n z = ∫ θ, g θ ∂phaseTwo := by
  let W (z : (Space3 × Angle) × ℝ) (θ : Angle) := if q z ∈ Q then K (q z) θ else 0
  have hW : Measurable (Function.uncurry W) := by
    have hz : Measurable (fun z : ((Space3 × Angle) × ℝ) × Angle => q z.1) :=
      hq.comp measurable_fst
    have hweight : Measurable (fun z : ((Space3 × Angle) × ℝ) × Angle => K (q z.1) z.2) :=
      hK.comp (hz.prodMk measurable_snd)
    exact Measurable.ite (hz hQ) hweight measurable_const
  obtain ⟨⟨C,hC,hb⟩,hnet⟩ := hk
  obtain ⟨M,hM⟩ := hm.1
  obtain ⟨r,he,hl⟩ := softMoment_finite hM hm.2 hW (by
    intro ε hε
    obtain ⟨G,hG,hcover⟩ := hnet ε hε
    refine ⟨insert 0 G,?_,?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨measurable_zero,0,fun _ => (norm_zero).le⟩
      exact hG g hg
    intro z
    by_cases hz : q z ∈ Q
    · obtain ⟨g,hg,hd⟩ := hcover _ hz
      exact ⟨g,Finset.mem_insert_of_mem hg,fun θ => by
        simpa only [W,ite_eq_left hz] using hd θ⟩
    exact ⟨0,Finset.mem_insert_self _ _,fun θ => by
      simp [W,hz,hε.le]⟩)
  refine ⟨r,hl,fun n => ?_⟩
  filter_upwards [softMoment_section_mem (f n),he n] with z hz hr
  refine ⟨momentFinite_integrable hz (a := W z) hW.of_uncurry_left
    (C := C) ?_,hr⟩
  intro θ
  by_cases h : q z ∈ Q
  · simpa only [W,Function.uncurry,Function.comp_apply,id_eq,ite_eq_left h] using
      hb _ h θ
  simpa only [W,Function.uncurry,Function.comp_apply,id_eq,ite_eq_right h,
    norm_zero] using hC

/-- The actual angular output for one pair of spin slots. The test may
vary with the scale and with the other spin slots. -/
theorem softMoment_rows (d : Canonical.ActiveBands.Data) (l : ℕ)
    (hQ : IsCompact Q) (hf : ∀ q ∈ Q, total q ∈ futureCone) (ϑ : Cutoff)
    {u : ℕ → Sector 2} {F : ℕ → Spins 2 → SoftMomentL2}
    (hF : ∀ n, SoftMomentRep ϑ (u n) (F n)) (hdec : ∀ b, SoftMomentDecay (fun n => F n b))
    (i j : Spins 2) :
    ∃ r : ℕ → SoftMomentL2, Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ᵐ z ∂softMomentMeasure,
        let P := momentumAt ϑ z.1.1 z.2
        let g := fun θ => softMomentKernel d c l Q (boostedRestPair P θ) (softMomentPair ϑ z) i j *
          (softMomentDensity ϑ z * u n (boostedRestPair P θ) i)
        Integrable g phaseTwo ∧ r n z = ∫ θ, g θ ∂phaseTwo := by
  have hpair : Measurable (softMomentPair ϑ) := by
    refine measurable_boostedRestPair.comp (f := fun z : (Space3 × Angle) × ℝ =>
      (momentumAt ϑ z.1.1 z.2,z.1.2)) ?_
    unfold momentumAt massAt
    fun_prop
  choose R hlim hR using fun b => softMoment_row (hdec b) hpair hQ.measurableSet
    (measurable_softMomentWeight d c l i j b) (softMoment_net d c l i j b hQ hf)
  refine ⟨fun n => ∑ b, R b n,?_,fun n => ?_⟩
  · simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun b _ => hlim b
  filter_upwards [softMoment_section (hF n i),ae_all_iff.mpr (fun b => hR b n),
    Lp.coeFn_finsetSum Finset.univ (fun b => R b n)] with z hz hr hs
  intro P g
  let W (b : Spins 2) (θ : Angle) :=
    softMomentRow d c l Q ϑ i j b z θ * F n b ((z.1.1,θ),z.2)
  have he : g =ᵐ[phaseTwo] fun θ => ∑ b, W b θ := by
    filter_upwards [hz] with θ ht
    change softMomentKernel d c l Q (boostedRestPair P θ) (softMomentPair ϑ z) i j *
      ((halfDensity 2 (massAt ϑ z.2) P.1 : ℂ) * u n (boostedRestPair P θ) i) = _
    rw [ht,Finset.mul_sum]
    have htot : total (softMomentPair ϑ z) = P :=
      total_boostedRestPair _ (momentumAt_future _ _ _) _
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : softMomentPair ϑ z ∈ Q
    · simp only [W,softMomentKernel,softMomentRow,ite_eq_left h,softMomentWeight,htot,mul_assoc,P]
    simp only [W,softMomentKernel,softMomentRow,ite_eq_right h,zero_mul]
  have hi (b : Spins 2) (_ : b ∈ Finset.univ) : Integrable (W b) phaseTwo := (hr b).1
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [hs,Finset.sum_apply,integral_congr_ae he,integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun b _ => (hr b).2

end QG.Scalar.Scattering
