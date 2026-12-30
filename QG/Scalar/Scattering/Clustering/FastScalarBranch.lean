import QG.Scalar.Scattering.Clustering.FastScalarAnnular
import QG.Scalar.Scattering.Clustering.FastCubicEnvelope

/-! The annular scalar branch with the physical shear and gap filters. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Fields

open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private rareSplitGap_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private def fastScalarBranchFiltered (c : Constants) (δ R : ℝ) (α β : ℂ) (i j : Axis)
    (A G : Space3 × Space3 → ℝ) (g : Sector 2) (k : Shell 3) : ℂ := by
  classical
  exact
    let z := (k 0, k 1)
    let P := rarePairPrefactor c z i j
    let S := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
    if ‖z.1‖ ∈ Set.Icc δ R then
      (α * (A z : ℂ) * (P / S) + β * (G z : ℂ) * (P * (1 / (rareSplitGap z : ℂ) - 1 / S))) *
        g ![k 0 + k 1, k 2] (fun _ => sc)
    else 0

/-- The tensor-first opening coefficient applied to the scalar component of the
incoming pair, with the first daughter restricted to the tensor annulus. -/
def fastScalarBranch (c : Constants) (cut : ShearCut) (D : RareGapCut) (δ R : ℝ)
    (α β : ℂ) (i j : Axis) (L : ℝ) (g : Sector 2) (k : Shell 3) : ℂ :=
  fastScalarBranchFiltered c δ R α β i j (rareShearFilter cut L) (rareGapFilter cut D L) g k

private theorem fastScalarBranchFiltered_measurable (c : Constants) (δ R : ℝ) (α β : ℂ)
    (i j : Axis) {A G : Space3 × Space3 → ℝ} (hA : Measurable A) (hG : Measurable G)
    {g : Sector 2} (hg : Measurable (fun p => g p (fun _ => sc))) :
    Measurable (fastScalarBranchFiltered c δ R α β i j A G g) := by
  classical
  let z (k : Shell 3) := (k 0, k 1)
  have hz : Measurable z := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let p (k : Shell 3) : Shell 2 := ![k 0 + k 1, k 2]
  have hp : Measurable p := by
    apply measurable_pi_iff.mpr
    intro b
    fin_cases b
    · exact (measurable_pi_apply 0).add (measurable_pi_apply 1)
    · exact measurable_pi_apply 2
  have hQ := tt_component_measurable i j
  have hPref : Measurable (fun z : Space3 × Space3 => rarePairPrefactor c z i j) := by
    unfold rarePairPrefactor
    dsimp only
    fun_prop
  have hSum : Measurable (fun z : Space3 × Space3 =>
      ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)) :=
    ((measurable_fst.norm.add measurable_snd.norm).add
      (measurable_fst.add measurable_snd).norm).complex_ofReal
  have hOne : Measurable (fun _ : Shell 3 => (1 : ℂ)) := measurable_const
  have hRecip := (hOne.div (rareSplitGap_continuous.measurable.complex_ofReal.comp hz)).sub
    (hOne.div (hSum.comp hz))
  have hMask : MeasurableSet {k : Shell 3 | ‖(z k).1‖ ∈ Set.Icc δ R} :=
    measurableSet_Icc.preimage (measurable_fst.comp hz).norm
  exact Measurable.ite hMask
    ((((measurable_const.mul (hA.comp hz).complex_ofReal).mul
      ((hPref.comp hz).div (hSum.comp hz))).add
      ((measurable_const.mul (hG.comp hz).complex_ofReal).mul
        ((hPref.comp hz).mul hRecip))).mul (hg.comp hp)) measurable_const

private theorem fastScalarBranch_pair_quasi :
    Measure.QuasiMeasurePreserving (fun k : Shell 3 => (k 0, k 1)) volume volume := by
  have hSplit := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) (Fin.last 2)
  exact (volume_preserving_piFinTwo (fun _ => Space3)).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_snd.comp hSplit.quasiMeasurePreserving)

/-- The filtered scalar branches are measurable and have a common (L^2)
majorant. On every subsequence, a further subsequence converges almost
everywhere when the incoming scalar packets have the corresponding
pointwise subsequence property. All measures here are product Lebesgue. -/
theorem fastScalar_branch (c : Constants) (cut : ShearCut) (D : RareGapCut) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (α β : ℂ) (i j : Axis)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop) (g : ℕ → Sector 2)
    (hg : ∀ l i, Measurable (fun p => g l p i)) {B : ℝ}
    (hB : ∀ l p i, ‖g l p i‖ ≤ B)
    (hSupport : ∀ l p i, g l p i ≠ 0 → ∀ b, ‖p b‖ ∈ Set.Icc δ R)
    (hCompact : ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g' : Sector 2, ∀ p i, Tendsto (fun l => g (s (r l)) p i) atTop (𝓝 (g' p i))) :
    let f := fun l => fastScalarBranch c cut D δ R α β i j (L l) (g l)
    (∀ l, AEMeasurable (f l) volume) ∧ ∃ M : Shell 3 → ℝ, MemLp M 2 volume ∧
      (∀ l, ∀ᵐ k ∂volume, ‖f l k‖ ≤ M k) ∧
      (∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ h : Shell 3 → ℂ,
        ∀ᵐ k ∂volume, Tendsto (fun l => f (s (r l)) k) atTop (𝓝 (h k))) := by
  classical
  intro f
  refine ⟨fun l => (fastScalarBranchFiltered_measurable c δ R α β i j
    (rareShearFilter_measurable cut (L l)) (rareGapFilter_measurable cut D (L l))
    (hg l _)).aemeasurable, ?_⟩
  obtain ⟨C, hC, hPrice⟩ := fastScalar_annular c hδ hR
  let K := Metric.closedBall (0 : Shell 3) (2 * R)
  let M := K.indicator (fun k => ((‖α‖ + ‖β‖) * C * max B 0) / Real.sqrt ‖k 1‖)
  have hM (k : Shell 3) : 0 ≤ M k := by
    by_cases hk : k ∈ K
    · rw [show M k = _ from Set.indicator_of_mem hk _]
      positivity
    · rw [show M k = 0 from Set.indicator_of_notMem hk _]
  refine ⟨M, fastCubic_envelope 1 (isCompact_closedBall _ _) _, ?_, ?_⟩
  · intro l
    have hNonzero : ∀ᵐ k : Shell 3 ∂volume, k 1 ≠ 0 :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure Space3)) 1).ae
        (Measure.ae_ne volume 0)
    filter_upwards [hNonzero] with k hk
    let z := (k 0, k 1)
    let p : Shell 2 := ![k 0 + k 1, k 2]
    let a := g l p (fun _ => sc)
    let P := rarePairPrefactor c z i j
    let S := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
    let A := (rareShearFilter cut (L l) z : ℂ)
    let G := (rareGapFilter cut D (L l) z : ℂ)
    change ‖if ‖z.1‖ ∈ Set.Icc δ R then
      (α * A * (P / S) + β * G * (P * (1 / (rareSplitGap z : ℂ) - 1 / S))) * a else 0‖ ≤ M k
    by_cases hz : ‖z.1‖ ∈ Set.Icc δ R
    · rw [ite_eq_left hz]
      by_cases ha : a = 0
      · simpa only [ha, mul_zero, norm_zero] using hM k
      have hParent : ‖z.1 + z.2‖ ∈ Set.Icc δ R := hSupport l p _ ha 0
      have hRest : ‖k 2‖ ∈ Set.Icc δ R := hSupport l p _ ha 1
      have hSecond : ‖k 1‖ ≤ 2 * R := by
        calc
          ‖k 1‖ = ‖(z.1 + z.2) - z.1‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖z.1 + z.2‖ + ‖z.1‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith [hParent.2, hz.2]
      have hK : k ∈ K := by
        change k ∈ Metric.closedBall (0 : Shell 3) (2 * R)
        rw [Metric.mem_closedBall, dist_zero_right]
        apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * R)).mpr
        intro b
        fin_cases b
        · exact hz.2.trans (by linarith)
        · exact hSecond
        · exact hRest.2.trans (by linarith)
      obtain ⟨hShear, hGap⟩ := hPrice z hz hParent hk i j
      have hFiltered {d m x : ℂ} (hm : ‖m‖ ≤ 1) (hx : ‖x‖ ≤ C / Real.sqrt ‖k 1‖) :
          ‖d * m * x‖ ≤ ‖d‖ * (C / Real.sqrt ‖k 1‖) := by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg d) hm) hx
          (norm_nonneg x) (norm_nonneg d)
      have hA : ‖A‖ ≤ 1 := by
        simpa only [A, Complex.norm_real] using rareShearFilter_contract cut (L l) z
      have hG : ‖G‖ ≤ 1 := by
        simpa only [G, Complex.norm_real] using rareGapFilter_contract cut D (L l) z
      rw [norm_mul, show M k = _ from Set.indicator_of_mem hK _]
      calc
        _ ≤ (‖α‖ * (C / Real.sqrt ‖k 1‖) + ‖β‖ * (C / Real.sqrt ‖k 1‖)) * max B 0 :=
          mul_le_mul ((norm_add_le _ _).trans (add_le_add (hFiltered hA hShear) (hFiltered hG hGap)))
            ((hB l p _).trans (le_max_left _ _)) (norm_nonneg a) (by positivity)
        _ = _ := by simp only [div_eq_mul_inv]; ring
    · simpa only [ite_eq_right hz, norm_zero] using hM k
  · intro s hs
    obtain ⟨r, hr, g', hPoint⟩ := hCompact s hs
    let h := fastScalarBranchFiltered c δ R α β i j 1 1 g'
    refine ⟨r, hr, h, ?_⟩
    let L' : ℕ → ℝ := fun l => L (s (r l))
    have hL' : Tendsto L' atTop atTop := hL.comp (hs.tendsto_atTop.comp hr.tendsto_atTop)
    filter_upwards [fastScalarBranch_pair_quasi.ae (rareShearFilter_tendsto_ae cut L' hL'),
      fastScalarBranch_pair_quasi.ae (rareGapFilter_tendsto_ae cut D L' hL')] with k hA hG
    let z := (k 0, k 1)
    let P := rarePairPrefactor c z i j
    let S := ((‖z.1‖ + ‖z.2‖ + ‖z.1 + z.2‖ : ℝ) : ℂ)
    let p : Shell 2 := ![k 0 + k 1, k 2]
    by_cases hz : ‖z.1‖ ∈ Set.Icc δ R
    · have hAC : Tendsto (fun l => (rareShearFilter cut (L' l) z : ℂ)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hA
      have hGC : Tendsto (fun l => (rareGapFilter cut D (L' l) z : ℂ)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hG
      have hValue := (((hAC.const_mul α).mul_const (P / S)).add
        ((hGC.const_mul β).mul_const (P * (1 / (rareSplitGap z : ℂ) - 1 / S)))).mul
        (hPoint p (fun _ => sc))
      simpa only [f, h, fastScalarBranch, fastScalarBranchFiltered, z, L', P, S, p, hz, ite_true,
        Pi.one_apply, Complex.ofReal_one] using hValue
    · simpa only [f, h, fastScalarBranch, fastScalarBranchFiltered, z, hz, ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

end QG.Scalar.Scattering
