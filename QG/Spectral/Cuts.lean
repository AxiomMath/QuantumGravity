import QG.Spectral.Calculus

/-! Identification of unbounded multipliers by bounded or unbounded cutoffs.
Convergence of symbols is always for the given input law. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {S : Spectral H X}
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {g : ι → X → ℂ}
    {f : X → ℂ} {v w : H.E} {C : ℝ}

/-- Fatou's lemma in the maximal graph norm. A frequently bounded
subfamily suffices, and the bound survives the limit. -/
theorem graphOfCutBound [l.NeBot] (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    (hl : ∀ᵐ x ∂S.law v, Tendsto (fun i => g i x) l (𝓝 (f x)))
    (hb : ∃ᶠ i in l, ∃ y, Graph (S.mult (g i)) v y ∧ ‖y‖ ≤ C) :
    ∃ y, Graph (S.mult f) v y ∧ ‖y‖ ≤ C := by
  obtain ⟨_, y, _, hy⟩ := hb.exists
  let u (i : ι) (x : X) := ENNReal.ofReal (‖g i x‖ ^ 2)
  have hu (i) : Measurable (u i) := ((hg i).norm.pow_const 2).ennreal_ofReal
  have hm : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂S.law v) ≤ ENNReal.ofReal (C ^ 2) := by
    refine le_trans ?_ ((lintegral_liminf_le (μ := S.law v) (u := l) hu).trans
      (liminf_le_of_frequently_le' ?_))
    · apply lintegral_mono_ae
      filter_upwards [hl] with x hx
      exact ((ENNReal.tendsto_ofReal (hx.norm.pow 2)).liminf_eq).symm.le
    · apply hb.mono
      rintro i ⟨z, hz, hn⟩
      unfold u
      rw [← ofReal_integral_eq_lintegral_ofReal ((S.domain _ (hg i) _).mp hz.choose)
        (ae_of_all _ fun _ => sq_nonneg _), ← graphNorm S (hg i) hz]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (S.law v) := by
    refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_of_nonneg (sq_nonneg _)] using hm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨z, hz⟩ := graphExists.mp ((S.domain _ hf _).mpr hi)
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg y).trans hy)).mp ?_⟩
  rw [graphNorm S hf hz, ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact hm

/-- In particular, bounded norms of the ordinary sharp cuts are equivalent
to maximal graph membership with the same norm bound. -/
theorem sharpCutBound (S : Spectral H X) (hf : Measurable f) (v : H.E) (C : ℝ) :
    (∃ y, Graph (S.mult f) v y ∧ ‖y‖ ≤ C) ↔
      ∀ n, ‖S.bounded (cut f n) v‖ ≤ C := by
  constructor
  · rintro ⟨y, hy, hb⟩ n
    rw [(graphBandIff S hf).mp hy n, ← boundedInd S (bandMeas hf n)]
    exact ((S.bounded _).le_of_opNorm_le
      (boundedNorm S (indBB (bandMeas hf n)) zero_le_one (fun x => by
        by_cases hx : x ∈ band f n <;> simp [ind, hx])) y).trans (by rwa [one_mul])
  · intro h
    apply graphOfCutBound (l := atTop) hf (fun i => (cutBB hf i).1)
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr' ((bandMem f x).mono fun n hn =>
        (Set.indicator_of_mem hn f).symm)
    exact Frequently.of_forall fun n => ⟨_, graphBounded S (cutBB hf n) v, h n⟩

/-- Strong dominated convergence on a fixed vector for general measurable
multipliers. All outputs are those of the maximal graphs. -/
theorem graphDominated (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    {z : ι → H.E} (hz : ∀ i, Graph (S.mult (g i)) v (z i)) (hw : Graph (S.mult f) v w)
    {b : X → ℝ} (hb : Integrable b (S.law v))
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂S.law v, ‖g i x - f x‖ ^ 2 ≤ b x)
    (hl : ∀ᵐ x ∂S.law v, Tendsto (fun i => g i x) l (𝓝 (f x))) :
    Tendsto z l (𝓝 w) := by
  have hu (i) := (graphSpectral S (hg i)).mp (hz i)
  obtain ⟨hm, rfl⟩ := (graphSpectral S hf).mp hw
  let rep : Represents (fromSpectral S).action v (S.law v) := (fromSpectral S).repr v
  apply ((rep.iso.continuous.tendsto _).comp
    (sqDominated (fun i => (hu i).1) hm hb hd hl)).congr
  exact fun i => (hu i).2

/-- A dominated sequence of bounded cutoffs that converges a.e. tests the
whole graph in either direction, including vectors outside the domain. -/
theorem graphByCuts [l.NeBot] (hf : Measurable f) (hg : ∀ i, IsBoundedBorel (g i))
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂S.law v, ‖g i x‖ ≤ ‖f x‖)
    (hl : ∀ᵐ x ∂S.law v, Tendsto (fun i => g i x) l (𝓝 (f x))) :
    Graph (S.mult f) v w ↔ Tendsto (fun i => S.bounded (g i) v) l (𝓝 w) := by
  have he {u : H.E} (hu : Graph (S.mult f) v u) :
      Tendsto (fun i => S.bounded (g i) v) l (𝓝 u) := by
    apply graphDominated hf (fun i => (hg i).1) (fun i => graphBounded S (hg i) v)
      hu (((S.domain _ hf _).mp hu.choose).const_mul 4) _ hl
    filter_upwards [hd] with i hi
    filter_upwards [hi] with x hx
    calc
      _ ≤ (2 * ‖f x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith)) 2
      _ = _ := by ring
  refine ⟨he, fun h => ?_⟩
  have hb := h.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))
  obtain ⟨u, hu, _⟩ := graphOfCutBound hf (fun i => (hg i).1) hl
    (hb.frequently.mono fun i hi => ⟨_, graphBounded S (hg i) v, le_of_lt hi⟩)
  rwa [← tendsto_nhds_unique (he hu) h]

end QG.Spectral
