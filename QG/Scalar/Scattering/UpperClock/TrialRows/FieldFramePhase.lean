import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Products.FieldSpatialTransport
import QG.Scalar.Scattering.Transport.FieldFibrePhase
import QG.Scalar.Scattering.Transport.FieldOrbit
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

/-! Conditional absolute continuity and decay of positive field phases in
the Cartesian fibres of the physical frame. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellFrame Canonical.LogMass

open private trialSpatialChart_quasi trialCoefficients trialCoefficients_ae
  trialNormalization trialJacobian_pos from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

private theorem fieldFramePhase_total_measurable (k : ℕ) :
    Measurable (fun q : Shell k => (total q).2) := by
  unfold total nullVec
  fun_prop

private theorem fieldFramePhase_joint {c : Constants} {k : ℕ} (e : FieldEnergy c k) :
    (volume : Measure (Shell k)).map (fun u => ((total u).2, e.value (c.hbar⁻¹ • u))) ≪
      (volume : Measure Space3).prod (volume : Measure ℝ) := by
  have hk : 2 ≤ k := e.two.trans e.split.le
  obtain ⟨a, rfl⟩ : ∃ a, k = 2 + a := ⟨k - 2, by omega⟩
  let μ := (volume : Measure (Shell (2+a)))
  let J (u : Shell (2+a)) := ((total u).2, e.value (c.hbar⁻¹ • u))
  let Jπ (π : SignedPhasePartition (2+a)) (u : Shell (2+a)) :=
    ((total u).2, signedPhaseEnergy c π (c.hbar⁻¹ • u))
  have hJ : Measurable J := (fieldFramePhase_total_measurable _).prodMk
    (e.measurable.comp (measurable_const_smul _))
  have hJπ (π : SignedPhasePartition (2+a)) : Measurable (Jπ π) :=
    (fieldFramePhase_total_measurable _).prodMk ((signedPhaseEnergy_continuous c π).measurable.comp
      (measurable_const_smul _))
  have hphase (π : SignedPhasePartition (2+a)) (hp : FieldBlocks e.g π) :
      μ.map (Jπ π) ≪ (volume : Measure Space3).prod (volume : Measure ℝ) := by
    rcases fieldSpatialTransport c (a := a) (b := 0) (n := 0) ⟨e.g, hp, e.two, e.split⟩ with ha | hb
    · have hnil (u : Shell (2+a)) : Fin.append u (0 : Shell 0) = u := by
        rw [Fin.append_right_nil _ _ rfl]
        rfl
      simpa only [hnil, Jπ] using ha (0 : Shell 0)
    · obtain ⟨_, ⟨g, _, hg, hlt⟩, _⟩ := hb
      omega
  refine Measure.AbsolutelyContinuous.mk fun A hA hnull => ?_
  rw [Measure.map_apply hJ hA]
  have hall : ∀ᵐ u ∂μ, ∀ p : {π : SignedPhasePartition (2+a) // FieldBlocks e.g π},
      Jπ p.val u ∉ A := by
    apply ae_all_iff.mpr
    intro p
    have hn := hphase p.val p.property hnull
    rw [Measure.map_apply (hJπ p.val) hA] at hn
    have hn' : μ {u | Jπ p.val u ∈ A} = 0 := hn
    simpa only [ae_iff, not_not] using hn'
  have hout : ∀ᵐ u ∂μ, J u ∉ A := hall.mono fun u hu => by
    obtain ⟨π, hp, he⟩ := e.select (c.hbar⁻¹ • u)
    have h := hu ⟨π, hp⟩
    simpa only [Jπ, J, he] using h
  change μ {u | J u ∈ A} = 0
  simpa only [ae_iff, not_not] using hout

/-- The selected positive field energy has an absolutely continuous law for
almost every fixed physical spatial momentum. -/
theorem fieldFramePhase_ac {c : Constants} {n : ℕ} (e : FieldEnergy c (n+1)) :
    ∀ᵐ P : Space3 ∂volume,
      (volume : Measure (Shell n)).map (fun q => e.value (atSpatial c P q)) ≪
        (volume : Measure ℝ) := by
  let σ := (volume : Measure Space3)
  let μ := (volume : Measure (Shell n))
  let C (z : Space3 × Shell n) := c.hbar • atSpatial c z.1 z.2
  let E (z : Space3 × Shell n) := e.value (atSpatial c z.1 z.2)
  let J (u : Shell (n+1)) := ((total u).2, e.value (c.hbar⁻¹ • u))
  have hC : QuasiMeasurePreserving C (σ.prod μ) volume :=
    (quasiMeasurePreserving_smul (volume : Measure (Shell (n+1))) c.quantum.ne').comp
      (trialSpatialChart_quasi c n)
  have hE : Measurable E := e.measurable.comp (measurable_atSpatial c n)
  have hJ : Measurable J := (fieldFramePhase_total_measurable _).prodMk
    (e.measurable.comp (measurable_const_smul _))
  have hJC : J ∘ C = fun z => (z.1, E z) := by
    funext z
    exact Prod.ext (total_atSpatial c z.1 z.2)
      (congrArg e.value (inv_smul_smul₀ c.quantum.ne' (atSpatial c z.1 z.2)))
  have hac := (hC.absolutelyContinuous.map hJ).trans (fieldFramePhase_joint e)
  rw [Measure.map_map hJ hC.measurable, hJC] at hac
  have h := fieldFibrePhase_ac σ μ MeasurableSet.univ hE (by rw [restrict_univ]; exact hac)
  simpa only [mem_univ, ofPred_true, restrict_univ, E] using h

private theorem fieldFramePhase_wave_memLp {c : Constants} (x : Realized c) (v : x.H.E) (n : ℕ) :
    ∀ᵐ P : Space3 ∂volume, ∀ s : Spins (n+1),
      MemLp (fun q => fibreWave x v P n q s) 2 volume := by
  apply ae_all_iff.mpr
  intro s
  let κ : ℂ := trialNormalization c
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (trialJacobian_pos c) _).ne'
  let f := trialCoefficients x n v s
  have hf := trialMemLp_section (σ := (volume : Measure Space3))
    (ρ := (volume : Measure (Shell n))) (Lp.memLp f)
  filter_upwards [hf, Measure.ae_ae_of_ae_prod (trialCoefficients_ae x n v s)] with P hP he
  have hP' : MemLp (fun q => κ * fibreWave x v P n q s) 2 volume :=
    (memLp_congr_ae he).mp hP
  have hcancel : (κ⁻¹ • fun q => κ * fibreWave x v P n q s) = fun q => fibreWave x v P n q s := by
    funext q
    change κ⁻¹ * (κ * fibreWave x v P n q s) = fibreWave x v P n q s
    rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  rw [← hcancel]
  exact hP'.const_smul κ⁻¹

/-- Every square-integrable frame column has zero limiting pairing with a
positive field phase, along each fixed sequence escaping every compact
time intervals. -/
theorem fieldFramePhase {c : Constants} (x : Realized c) {k : ℕ} (e : FieldEnergy c k)
    (v : x.H.E) {t : ℕ → ℝ} (ht : Tendsto t atTop (cocompact ℝ)) :
    ∀ᵐ P : Space3 ∂volume, ∀ z : Canonical.CellFrame.Fibre, (∀ n s, MemLp (fun q => z n q s) 2 volume) →
      Tendsto (fun r => fibreInner z (fibreWave x (e.family x v (t r)) P)) atTop (𝓝 0) := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) e.split
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  let E (P : Space3) (q : Shell n) := e.value (atSpatial c P q)
  have hsame : ∀ᵐ P : Space3 ∂volume, ∀ r : ℕ, ∀ᵐ q : Shell n ∂volume,
      fibreWave x (e.family x v (t r)) P n q =
        cis (-(t r / c.hbar) * E P q) • fibreWave x v P n q := by
    apply ae_all_iff.mpr
    intro r
    exact Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae
      (fieldSectorPhase_wave x e.measurable e.symm (t r) v).1)
  have hother : ∀ᵐ P : Space3 ∂volume, ∀ r m : ℕ, m ≠ n →
      ∀ᵐ q : Shell m ∂volume, fibreWave x (e.family x v (t r)) P m q = 0 := by
    refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun m => ?_
    by_cases hm : m = n
    · exact Eventually.of_forall fun _ hm' => (hm' hm).elim
    · have he := e.other x v (t r) (show m+1 ≠ n+1 by omega)
      exact (Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c m).ae he)).mono fun _ h _ => h
  have htime : Tendsto (fun t : ℝ => t / c.hbar) (cocompact ℝ) (cocompact ℝ) := by
    nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
    rw [← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun t : ℝ => ‖t / c.hbar‖) (cocompact ℝ) atTop
    simp only [norm_div, Real.norm_of_nonneg c.quantum.le]
    exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum
  filter_upwards [fieldFramePhase_ac e, fieldFramePhase_wave_memLp x v n, hsame, hother]
    with P hac hv hs ho
  intro z hz
  let a (q : Shell n) := ∑ s, conj (z n q s) * fibreWave x v P n q s
  have ha : Integrable a volume := by
    apply integrable_finsetSum
    intro s _
    have hconj := (hz n s).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (hz n s).aestronglyMeasurable)
      (Eventually.of_forall fun q => (Complex.norm_conj (z n q s)).symm)
    exact hconj.integrable_mul (hv s)
  have hE : Measurable (E P) :=
    (e.measurable.comp (measurable_atSpatial c n)).comp (measurable_const.prodMk measurable_id)
  have hlim := (fieldOrbit_tendsto_of_ac hE hac a ha).comp (htime.comp ht)
  refine hlim.congr fun r => ?_
  change (∫ q, a q * cis (-((t r / c.hbar) * E P q))) =
    fibreInner z (fibreWave x (e.family x v (t r)) P)
  rw [fibreInner, tsum_eq_single n]
  · unfold fibrePair
    apply integral_congr_ae
    filter_upwards [hs r] with q hq
    simp only [a, Finset.sum_mul, hq, Pi.smul_apply, smul_eq_mul, neg_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  · intro m hm
    unfold fibrePair
    calc
      _ = ∫ _ : Shell m, (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [ho r m hm] with q hq
        simp only [hq, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      _ = _ := integral_zero _ _

end QG.Scalar.Scattering
