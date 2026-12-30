import QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
import QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
import QG.Recognition.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Shrinking seven neighboring bands leaves an arbitrarily small vacancy
loss, uniformly on prescribed compact sets of physical Fock vectors. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.ReserveFibre
open scoped Classical Topology ENNReal

namespace QG.Scalar.Binding.ReserveVacancyLimit

open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private enorm_Lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private indicatorCLM indicatorValue_ae from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks

variable {c : Constants} (x : Realized c)

private def low (c : Constants) (t : ℝ) : Set Occupation :=
  {q | ∃ i : Fin q.1, frequency c (q.2.1 i) ∈ Ioo 0 t}

private theorem low_measurable (t : ℝ) : MeasurableSet (low c t) := by
  change MeasurableSet[⨅ n : ℕ, MeasurableSpace.map (Sigma.mk n) inferInstance] _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {z : Shell n × Spins n | ∃ i : Fin n, frequency c (z.1 i) ∈ Ioo 0 t}
  have he : {z : Shell n × Spins n | ∃ i : Fin n, frequency c (z.1 i) ∈ Ioo 0 t} =
      ⋃ i : Fin n, (fun z : Shell n × Spins n => frequency c (z.1 i)) ⁻¹' Ioo 0 t := by
    ext q
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  have hf : Measurable (fun z : Shell n × Spins n => frequency c (z.1 i)) := by
    unfold frequency
    fun_prop
  exact hf measurableSet_Ioo

private def lowRead (t : ℝ) : x.H.E →L[ℂ] Lp ℂ 2 occupationMeasure :=
  (indicatorCLM (low_measurable (c := c) t)).comp (OccupationRead.read x).toContinuousLinearMap

private theorem lowRead_ae (t : ℝ) (v : x.H.E) :
    lowRead x t v =ᵐ[occupationMeasure] (low c t).indicator (OccupationRead.read x v) :=
  indicatorValue_ae (low_measurable (c := c) t) _

private theorem lowRead_contracts (t : ℝ) (v : x.H.E) : ‖lowRead x t v‖ ≤ ‖v‖ := by
  rw [← (OccupationRead.read x).norm_map v]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lowRead_ae x t v] with q hq
  rw [hq]
  by_cases h : q ∈ low c t
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

private theorem low_empty_eventually (q : Occupation) : ∀ᶠ t : ℝ in 𝓝 0, q ∉ low c t := by
  have hf (i : Fin q.1) : ∀ᶠ t : ℝ in 𝓝 0, frequency c (q.2.1 i) ∉ Ioo 0 t := by
    by_cases h : 0 < frequency c (q.2.1 i)
    · exact (eventually_lt_nhds h).mono fun _ ht hm => (lt_asymm ht hm.2)
    · exact Eventually.of_forall fun _ hm => h hm.1
  have h := eventually_all.mpr hf
  exact h.mono fun _ ht ⟨i, hi⟩ => ht i hi

private theorem tends_lowRead (v : x.H.E) : Tendsto (fun t => lowRead x t v) (𝓝 0) (𝓝 0) := by
  let w := OccupationRead.read x v
  let g (t : ℝ) (q : Occupation) := (low c t).indicator (fun q => ‖w q‖ₑ ^ (2 : ℕ)) q
  have hg : Tendsto (fun t => ∫⁻ q, g t q ∂occupationMeasure) (𝓝 0) (𝓝 0) := by
    rw [← lintegral_zero (μ := occupationMeasure)]
    apply tendsto_lintegral_filter_of_dominated_convergence'
      (fun q => ‖w q‖ₑ ^ (2 : ℕ))
    · exact Eventually.of_forall fun t =>
        (((Lp.stronglyMeasurable w).measurable.enorm.pow_const 2).indicator
          (low_measurable (c := c) t)).aemeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun q =>
        indicator_le_self' (fun _ _ => zero_le) q
    · rw [← enorm_Lp_sq w]
      finiteness
    · exact ae_of_all _ fun q =>
        tendsto_const_nhds.congr' ((low_empty_eventually (c := c) q).mono fun _ ht =>
          (indicator_of_notMem ht _).symm)
  have he (t : ℝ) : ‖lowRead x t v‖ₑ ^ (2 : ℕ) =
      ∫⁻ q, g t q ∂occupationMeasure := by
    rw [enorm_Lp_sq]
    apply lintegral_congr_ae
    filter_upwards [lowRead_ae x t v] with q hq
    rw [hq]
    by_cases h : q ∈ low c t <;> simp [g, h, w]
  have he' := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (hg.congr fun t => (he t).symm))
  have hs : Tendsto (fun t => ‖lowRead x t v‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_zero] using he'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hs)

private theorem uniform_lowRead {K : Set x.H.E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun t v => lowRead x t v) (fun _ => 0) (𝓝 (0 : ℝ)) K := by
  apply QG.Recognition.compactUniform hK continuousOn_const
  intro v _
  have hpoint := (tends_lowRead x v).comp (tendsto_fst (f := 𝓝 (0 : ℝ)) (g := 𝓝[K] v))
  apply hpoint.congr_dist
  have hv : Tendsto (fun i : ℝ × x.H.E => i.2) (𝓝 (0 : ℝ) ×ˢ 𝓝[K] v) (𝓝 v) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := v)).dist hv
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa only [dist_self] using h)
  intro i
  simp only [dist_eq_norm, Function.comp_apply, ← map_sub]
  exact lowRead_contracts x i.1 (v - i.2)

private theorem vacancy_loss_le {H : Harmonics} (a : Body.Reserve H) (j : ℕ) {t : ℝ}
    (hcap : ∀ k ∈ Body.neighbours j, a.δ k ≤ t) (v : x.H.E) :
    ‖v - ReservedRegister.vacancy a x j v‖ ≤ ‖lowRead x t v‖ := by
  let V := ReservedRegister.vacancy a x j
  let u := OccupationRead.read x (v - V v)
  change ‖v - V v‖ ≤ _
  rw [← (OccupationRead.read x).norm_map (v - V v)]
  change ‖u‖ ≤ _
  apply Lp.norm_le_norm_of_ae_le
  have hV : OccupationRead.read x (V v) =ᵐ[occupationMeasure] fun q =>
      if Body.vacant a c j q.2.1 q.2.2 then x.F.wave q.1 v q.2.1 q.2.2 else 0 := by
    refine (OccupationRead.read_ae x (V v)).trans (ae_occupation_iff.mpr fun i => ?_)
    exact (ReservedRegister.vacancy_wave a x j i.1 v).mono fun _ hk => hk i.2
  have hu : u = OccupationRead.read x v - OccupationRead.read x (V v) := map_sub _ _ _
  filter_upwards [hV, OccupationRead.read_ae x v, lowRead_ae x t v,
    Lp.coeFn_sub (OccupationRead.read x v) (OccupationRead.read x (V v))] with q hV hraw hlo hs
  rw [hu, hs, Pi.sub_apply, hV, hlo]
  by_cases h : Body.vacant a c j q.2.1 q.2.2
  · rw [hraw, ite_eq_left h, sub_self, norm_zero]
    exact norm_nonneg _
  · have hq : q ∈ low c t := by
      obtain ⟨i, hi⟩ := not_forall.mp h
      obtain ⟨hslot, _⟩ := not_imp.mp hi
      obtain ⟨k, hk, hfreq⟩ := hslot
      exact ⟨i, (half_pos (a.small k).1.1).trans hfreq.1, hfreq.2.trans_le (hcap k hk)⟩
    rw [ite_eq_right h, sub_zero, indicator_of_mem hq]

/-- One reserve stays below the supplied native widths and gives the
prescribed vacancy error on each compact physical family at once. -/
theorem exists_reserve_for_compacts (H : Harmonics) (native : ℕ → ℝ) (hn : ∀ k, 0 < native k)
    (K : ℕ → Set x.H.E) (hK : ∀ j, IsCompact (K j))
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ a : Body.Reserve H, (∀ k, a.δ k < native k) ∧
      ∀ j v, v ∈ K j → ‖v - ReservedRegister.vacancy a x j v‖ < ε j := by
  have hselect (j : ℕ) : ∃ t > (0 : ℝ), ∀ v ∈ K j, ‖lowRead x t v‖ < ε j := by
    have ht := Metric.tendstoUniformlyOn_iff.mp (uniform_lowRead x (hK j)) (ε j) (hε j)
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp ht
    have hm : d / 2 ∈ Metric.ball (0 : ℝ) d := by
      change dist (d / 2) 0 < d
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]
      linarith
    refine ⟨d / 2, half_pos hd, ?_⟩
    simpa only [Set.mem_ofPred_eq, dist_zero_left, dist_zero_right] using hball hm
  choose t ht hbound using hselect
  have hmem (k : ℕ) : k ∈ Body.neighbours k :=
    mem_reserve_neighbours_iff.mpr ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  let I (k : ℕ) := (Body.neighbours k).inf' ⟨k, hmem k⟩ t
  have hI (k : ℕ) : 0 < I k := (Finset.lt_inf'_iff _).mpr fun j _ => ht j
  let cap (k : ℕ) := min (native k) (I k)
  have hc (k : ℕ) : 0 < cap k := lt_min (hn k) (hI k)
  let a := reserveBelow H cap hc
  refine ⟨a, fun k => (reserveBelow_width_lt H cap hc k).trans_le (min_le_left _ _), ?_⟩
  intro j v hv
  refine (vacancy_loss_le x a j ?_ v).trans_lt (hbound j v hv)
  intro k hk
  have hjk := mem_reserve_neighbours_iff.mpr (mem_reserve_neighbours_iff.mp hk).symm
  exact (reserveBelow_width_lt H cap hc k).le.trans
    ((min_le_right _ _).trans (Finset.inf'_le t hjk))

end QG.Scalar.Binding.ReserveVacancyLimit
