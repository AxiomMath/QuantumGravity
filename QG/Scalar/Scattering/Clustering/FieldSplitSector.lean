import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
import QG.Scalar.Scattering.Clustering.FieldSplit

/-! The split terms have vanishing scalar products in a fixed sector at one
late end and between independently late incoming and outgoing ends. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem split_phase_integrable {n : ℕ} {a : Shell n → ℝ} (ha : Measurable a)
    {f : Shell n → ℂ} (hf : Integrable f) :
    Integrable (fun k => cis (a k) * f k) := by
  have hc : Continuous cis := by
    unfold cis
    fun_prop
  exact hf.bdd_mul (c := 1) (hc.measurable.comp ha).aestronglyMeasurable
    (.of_forall fun k => (Complex.norm_exp_I_mul_ofReal (a k)).le)

private theorem split_conj_phase (x y : ℝ) : conj (cis y) * cis x = cis (x - y) := by
  have hc (t : ℝ) : conj (cis t) = cis (-t) := by
    simp [cis, ← Complex.exp_conj]
  rw [hc, mul_comm, sub_eq_add_neg]
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- The split sector converges weakly at either signed end against every
fixed Cartesian sector of square-integrable spin coordinates. -/
theorem splitSector_weak (c : Constants) {n : ℕ} {f : SignedPhasePartition n → Sector n}
    (hf : SplitCoefficients f) (out : Bool) {v : Sector n}
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume) :
    Tendsto (fun t => sectorInner v (splitSector c t f)) (times out) (𝓝 0) := by
  classical
  let : (times out).IsCountablyGenerated := by
    cases out
    · exact inferInstanceAs (atBot : Filter ℝ).IsCountablyGenerated
    · exact inferInstanceAs (atTop : Filter ℝ).IsCountablyGenerated
  let a (p : SignedPhasePartition n) (t : ℝ) (k : Shell n) := t * splitGap c p k
  let A (i : Spins n) (p : SignedPhasePartition n) (t : ℝ) (k : Shell n) :=
    cis (a p t k) * (conj (v k i) * f p k i)
  have ha (p : SignedPhasePartition n) (t : ℝ) : Measurable (a p t) :=
    (splitGap_continuous c p).measurable.const_mul _
  have hi (i : Spins n) (p : SignedPhasePartition n) :
      Integrable (fun k => conj (v k i) * f p k i) := (hv i).star.integrable_mul (hf.finite p i)
  have hA (t : ℝ) (i : Spins n) (p : SignedPhasePartition n) : Integrable (A i p t) :=
    split_phase_integrable (ha p t) (hi i p)
  have hterm (i : Spins n) (p : SignedPhasePartition n) :
      Tendsto (fun t => ∫ k, A i p t k) (times out) (𝓝 0) := by
    by_cases hp : IsSplitPartition p
    · apply field_dilation (a p) (ha p) ?_ ?_ (hi i p)
      · intro t r hr k
        simp only [a, splitGap_smul c p r hr]
        ring
      · filter_upwards [splitGap_pos c hp] with k hk
        cases out
        · exact (tendsto_id.atBot_mul_const hk).mono_right atBot_le_cocompact
        · exact (tendsto_id.atTop_mul_const hk).mono_right atTop_le_cocompact
    · simpa [A, hf.split p hp] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (times out) (𝓝 0))
  have hsum : Tendsto (fun t => ∑ i, ∑ p, ∫ k, A i p t k) (times out) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ (fun p _ => hterm i p))
  refine hsum.congr fun t => ?_
  simp only [sectorInner, splitSector, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun p _ => by
    simpa only [A, mul_comm (conj (v _ i)), mul_assoc] using hA t i p))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_finsetSum _ (fun p _ => hA t i p)]
  apply integral_congr_ae
  refine .of_forall fun k => Finset.sum_congr rfl fun p _ => ?_
  dsimp only [A, a]
  ring

/-- The paired split sectors tend to zero when their two dates diverge
independently in the incoming and outgoing directions. -/
theorem splitSector_pair (c : Constants) {n : ℕ} {f g : SignedPhasePartition n → Sector n}
    (hf : SplitCoefficients f) (hg : SplitCoefficients g) :
    Tendsto (fun t : ℝ × ℝ => sectorInner (splitSector c t.2 g) (splitSector c t.1 f))
      (atBot ×ˢ atTop) (𝓝 0) := by
  classical
  let dates : Filter (ℝ × ℝ) := atBot ×ˢ atTop
  let : dates.IsCountablyGenerated :=
    inferInstanceAs (atBot ×ˢ atTop : Filter (ℝ × ℝ)).IsCountablyGenerated
  let a (p q : SignedPhasePartition n) (t : ℝ × ℝ) (k : Shell n) :=
    t.1 * splitGap c p k - t.2 * splitGap c q k
  let A (i : Spins n) (q p : SignedPhasePartition n) (t : ℝ × ℝ) (k : Shell n) :=
    cis (a p q t k) * (conj (g q k i) * f p k i)
  have ha (p q : SignedPhasePartition n) (t : ℝ × ℝ) : Measurable (a p q t) :=
    ((splitGap_continuous c p).measurable.const_mul _).sub
      ((splitGap_continuous c q).measurable.const_mul _)
  have hi (i : Spins n) (q p : SignedPhasePartition n) :
      Integrable (fun k => conj (g q k i) * f p k i) :=
    (hg.finite q i).star.integrable_mul (hf.finite p i)
  have hA (t : ℝ × ℝ) (i : Spins n) (q p : SignedPhasePartition n) : Integrable (A i q p t) :=
    split_phase_integrable (ha p q t) (hi i q p)
  have hterm (i : Spins n) (q p : SignedPhasePartition n) :
      Tendsto (fun t => ∫ k, A i q p t k) dates (𝓝 0) := by
    by_cases hp : IsSplitPartition p
    · by_cases hq : IsSplitPartition q
      · apply field_dilation (a p q) (ha p q) ?_ ?_ (hi i q p)
        · intro t r hr k
          simp only [a, splitGap_smul c p r hr, splitGap_smul c q r hr]
          ring
        · filter_upwards [splitGap_pos c hp, splitGap_pos c hq] with k hk hk'
          have h₁ : Tendsto (fun t : ℝ × ℝ => t.1 * splitGap c p k) dates atBot :=
            tendsto_fst.atBot_mul_const hk
          have h₂ : Tendsto (fun t : ℝ × ℝ => t.2 * splitGap c q k) dates atTop :=
            tendsto_snd.atTop_mul_const hk'
          refine Tendsto.mono_right (tendsto_atBot.2 fun b => ?_) atBot_le_cocompact
          filter_upwards [h₁.eventually (eventually_le_atBot (b / 2)),
            h₂.eventually (eventually_ge_atTop (-(b / 2)))] with t h₁t h₂t
          dsimp only [a]
          linarith
      · simp [A, hg.split q hq]
    · simp [A, hf.split p hp]
  have hsum : Tendsto (fun t => ∑ i, ∑ p, ∑ q, ∫ k, A i q p t k) dates (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ fun p _ =>
        tendsto_finsetSum Finset.univ fun q _ => hterm i q p)
  refine hsum.congr fun t => ?_
  have hpoint (k : Shell n) (i : Spins n) (q p : SignedPhasePartition n) :
      conj (cis (t.2 * splitGap c q k) * g q k i) *
        (cis (t.1 * splitGap c p k) * f p k i) = A i q p t k := by
    rw [map_mul]
    calc
      _ = (conj (cis (t.2 * splitGap c q k)) * cis (t.1 * splitGap c p k)) *
          (conj (g q k i) * f p k i) := by ring
      _ = _ := by rw [split_conj_phase]
  simp only [sectorInner, splitSector, map_sum, Finset.sum_mul, Finset.mul_sum, hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun p _ =>
    integrable_finsetSum _ (fun q _ => hA t i q p)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hA t i q p))]
  exact Finset.sum_congr rfl fun p _ => (integral_finsetSum _ (fun q _ => hA t i q p)).symm

end QG.Scalar.Scattering
