import QG.ScalarModel.Fock
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Closed relations at common Lebesgue points of a pair of amplitudes. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Scattering

open QG.ScalarModel

private theorem preserve_closedBall (p : Space3) (r : ℝ)
    (U : Space3 ≃ₗᵢ[ℝ] Space3) (hU : U p = p) :
    MeasurePreserving U (volume.restrict (closedBall p r)) (volume.restrict (closedBall p r)) := by
  have hpre : U ⁻¹' closedBall p r = closedBall p r := by
    ext k
    change dist (U k) p ≤ r ↔ dist k p ≤ r
    have hdist : dist (U k) p = dist k p := by
      simpa only [hU] using U.isometry.dist_eq k p
    rw [hdist]
  refine ⟨U.continuous.measurable, ?_⟩
  calc
    Measure.map U (volume.restrict (closedBall p r)) =
        (Measure.map U volume).restrict (closedBall p r) := by
      rw [Measure.restrict_map U.continuous.measurable isClosed_closedBall.measurableSet, hpre]
    _ = _ := by rw [U.measurePreserving.map_eq]

private theorem ae_fixed_isometry_relation_of_locallyIntegrable
    {E : Type*} [NormedAddCommGroup E] {G : Space3 → E} (hG : LocallyIntegrable G volume) :
    ∀ᵐ p ∂volume, ∀ U V : Space3 ≃ₗᵢ[ℝ] Space3, U p = p → V p = p →
      ∀ s : Set (E × E × E), IsClosed s →
        (∀ᵐ k ∂volume, (G k, G (U k), G (V k)) ∈ s) → (G p, G p, G p) ∈ s := by
  let μ : Measure Space3 := volume
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hG] with
    p hp U V hU hV s hs hrel
  by_contra hout
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (hs.isOpen_compl.mem_nhds (show (G p, G p, G p) ∈ sᶜ from hout))
  let F (k : Space3) : ℝ := ‖G k - G p‖
  let S (r : ℝ) := closedBall p r
  let A (r : ℝ) : ℝ := ⨍ k in S r, F k ∂μ
  have hA : Tendsto A (𝓝[>] 0) (𝓝 0) := hp.comp (Besicovitch.tendsto_filterAt μ p)
  have hbound : ∀ᵐ k ∂μ, ε ≤ F k + F (U k) + F (V k) := by
    filter_upwards [hrel] with k hk
    have hdist : ε ≤ dist (G k, G (U k), G (V k)) (G p, G p, G p) :=
      le_of_not_gt fun hlt => (hball (mem_ball.mpr hlt)) hk
    refine hdist.trans ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_eq_norm]
    change max (F k) (max (F (U k)) (F (V k))) ≤ _
    have hn (q : Space3) : 0 ≤ F q := norm_nonneg _
    exact max_le (by linarith [hn (U k), hn (V k)])
      (max_le (by linarith [hn k, hn (V k)]) (by linarith [hn k, hn (U k)]))
  have hLower : ∀ᶠ r in 𝓝[>] (0 : ℝ), ε ≤ A r + A r + A r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hfin : μ (S r) < ⊤ := (isCompact_closedBall p r).measure_lt_top
    have hpos : μ (S r) ≠ 0 := (measure_closedBall_pos μ p hr).ne'
    have hF : IntegrableOn F (S r) μ :=
      ((hG.integrableOn_isCompact (isCompact_closedBall p r)).sub
        (integrableOn_const hfin.ne)).norm
    have hMU := preserve_closedBall p r U hU
    have hMV := preserve_closedBall p r V hV
    have hFU : IntegrableOn (F ∘ U) (S r) μ := hMU.integrable_comp_of_integrable hF
    have hFV : IntegrableOn (F ∘ V) (S r) μ := hMV.integrable_comp_of_integrable hF
    have hAve (W : Space3 ≃ₗᵢ[ℝ] Space3) (hW : W p = p) :
        (⨍ k in S r, (F ∘ W) k ∂μ) = A r := by
      have hMW := preserve_closedBall p r W hW
      change (⨍ k in S r, F (W k) ∂μ) = ⨍ k in S r, F k ∂μ
      simp only [setAverage_eq]
      rw [hMW.integral_comp W.toHomeomorph.toMeasurableEquiv.measurableEmbedding F]
    have hmono : (⨍ _ in S r, ε ∂μ) ≤ (⨍ k in S r, ((F + F ∘ U) + F ∘ V) k ∂μ) := by
      simp only [setAverage_eq, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left
        (integral_mono_ae (integrableOn_const hfin.ne) ((hF.add hFU).add hFV) ?_)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)
      exact hbound.filter_mono ae_restrict_le
    rw [setAverage_const hpos hfin.ne, setAverage_add (hF.add hFU) hFV,
      setAverage_add hF hFU, hAve U hU, hAve V hV] at hmono
    exact hmono
  exact hε.not_ge (ge_of_tendsto (by simpa only [add_zero] using (hA.add hA).add hA) hLower)

/-- At almost every momentum, every closed relation between an amplitude pair and
its transforms by two linear isometries fixing that momentum holds on the diagonal. -/
theorem ae_fixed_isometry_relation (g f : Amp) (hg : Amplitude g) (hf : Amplitude f) :
    ∀ᵐ p ∂volume, ∀ U V : Space3 ≃ₗᵢ[ℝ] Space3, U p = p → V p = p →
      ∀ s : Set ((Fibre × Fibre) × (Fibre × Fibre) × (Fibre × Fibre)), IsClosed s →
        (∀ᵐ k ∂volume, ((g k, f k), (g (U k), f (U k)), (g (V k), f (V k))) ∈ s) →
        ((g p, f p), (g p, f p), (g p, f p)) ∈ s := by
  have hLp : MemLp (fun k => (g k, f k)) 2 volume :=
    memLp_prod_iff.mpr ⟨MemLp.of_eval hg.1, MemLp.of_eval hf.1⟩
  exact ae_fixed_isometry_relation_of_locallyIntegrable (hLp.locallyIntegrable (by norm_num))

end QG.Scalar.Scattering
