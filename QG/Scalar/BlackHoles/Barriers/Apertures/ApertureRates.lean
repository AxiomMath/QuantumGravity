import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureRatesFinite
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureRatesMeasure

/-! The accepted luminosity approaches the stationary luminosity uniformly
on the canonical mass-ratio interval, including changes in the angular list. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.Aperture (enlargedPlateau finiteRate)
open scoped Classical Topology

namespace QG.Scalar.Barriers

private def restrictTaper (d : Taper) (L : Finset Multiplet) (hL : L ⊆ d.list) : Taper where
  __ := d
  list := L
  valid i hi := d.valid i (hL hi)
  angle i := if i ∈ L then d.angle i else 0
  opening := by
    refine ⟨d.opening.1, d.opening.2.1, d.opening.2.2.1, d.opening.2.2.2.1,
      d.opening.2.2.2.2.1, d.opening.2.2.2.2.2.1, ?_⟩
    intro i
    constructor
    · by_cases hi : i ∈ L
      · simpa only [ite_eq_left hi] using (d.opening.2.2.2.2.2.2 i).1
      · simpa only [ite_eq_right hi] using (show (0 : ℝ) ∈ Icc 0 (Real.pi / 2) from
          ⟨le_rfl, by positivity⟩)
    · intro hi
      simp only [ite_eq_right hi]
  jost i hi := d.jost i (hL hi)

private def receivedSum (d : Taper) (L : Finset Multiplet) (ρ : ℝ) : ℝ :=
  ∑ i ∈ L, (multiplicity i : ℝ) * ∫ z in Ioi (0 : ℝ), apertureWeightedChannel d i ρ z

private theorem loss_bounds (d : Taper) (L : Finset Multiplet) (hL : L ⊆ d.list)
    {ρ l u : ℝ} (hρ : 0 < ρ) (hl : 0 < l)
    (ho : ∀ i ∈ L, ∀ z ∈ Icc l u, amplitudeOpen d i (z / ρ) = 1) :
    0 ≤ statRate d - ρ ^ 2 * accepted d ρ ∧
    statRate d - ρ ^ 2 * accepted d ρ ≤ statRate d - statRate (restrictTaper d L hL) +
      (∑ i ∈ L, (multiplicity i : ℝ)) * (∫ z in Ioi (0 : ℝ) \ Icc l u, apertureEnvelope z) := by
  have hre : ρ ^ 2 * accepted d ρ = receivedSum d d.list ρ := accepted_rescale d hρ
  rw [hre]
  have hle : receivedSum d d.list ρ ≤ statRate d := by
    unfold receivedSum statRate spectralSum
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact setIntegral_mono_on (apertureWeightedChannel_integrable d hi ρ) (taper_integrable d hi)
      measurableSet_Ioi fun _ hz => (apertureWeightedChannel_bounds d hi ρ hz).2
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hsub : receivedSum d L ρ ≤ receivedSum d d.list ρ := by
    unfold receivedSum
    refine Finset.sum_le_sum_of_subset_of_nonneg hL fun i hi _ =>
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae ?_)
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hz =>
      (apertureWeightedChannel_bounds d hi ρ hz).1
  have hloss : statRate (restrictTaper d L hL) - receivedSum d L ρ ≤
      (∑ i ∈ L, (multiplicity i : ℝ)) * (∫ z in Ioi (0 : ℝ) \ Icc l u, apertureEnvelope z) := by
    change (∑ i ∈ L, (multiplicity i : ℝ) * ∫ z in Ioi (0 : ℝ), apertureChannel d i z) -
      (∑ i ∈ L, (multiplicity i : ℝ) * ∫ z in Ioi (0 : ℝ), apertureWeightedChannel d i ρ z) ≤ _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (apertureWeightedChannel_loss d (hL hi) ρ hl (ho i hi))
      (Nat.cast_nonneg _)
  linarith only [hsub, hloss]

/-- Along any filter, a receding taper, cofinal opening of the multiplets and
opening on every compact positive frequency band give both accuracy fields.
The stage error is measured using the finite rate of the actual list. -/
theorem aperture_accuracy (F : Barrier) {I : Type*} {f : Filter I} (d : I → Taper)
    (hD : Tendsto (fun n => (d n).D) f atTop)
    (hremove : Tendsto (fun n => statRate (d n) - finiteRate F (d n).list) f (𝓝 0))
    (hangles : ∀ i : Multiplet, validMode i.1 i.2 →
      ∀ᶠ n in f, i ∈ (d n).list ∧ (d n).angle i = Real.pi / 2)
    (hmask : ∀ l u : ℝ, 0 < l → l ≤ u → ∀ᶠ n in f, ∀ k ∈ Icc l u, (d n).σ k = 1) :
    Tendsto (fun n => statRate (d n)) f (𝓝 (alpha F)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in f, discrepancy (d n) ε := by
  have hfin := finiteRate_tendsto F (L := fun n => (d n).list) (fun n => (d n).valid)
    (fun i hi => (hangles i hi).mono fun _ h => h.1)
  have hstat : Tendsto (fun n => statRate (d n)) f (𝓝 (alpha F)) := by
    simpa only [sub_add_cancel, zero_add] using hremove.add hfin
  refine ⟨hstat, fun ε hε => ?_⟩
  have hbudget : 0 < ε / 8 := by positivity
  obtain ⟨L, hv, hcore⟩ := exists_finiteRate_close F hbudget
  obtain ⟨D, hready⟩ := taper_adequate F L hbudget
  let N := ∑ i ∈ L, (multiplicity i : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hNpos : 0 < N + 1 := by positivity
  obtain ⟨l, u, hl, hlu, htail⟩ := apertureEnvelope_small_tails (show 0 < ε / 8 / (N + 1) by positivity)
  have hcost : N * (∫ z in Ioi (0 : ℝ) \ Icc l u, apertureEnvelope z) ≤ ε / 8 := by
    calc
      _ ≤ N * (ε / 8 / (N + 1)) := mul_le_mul_of_nonneg_left htail.le hN
      _ ≤ (N + 1) * (ε / 8 / (N + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
      _ = _ := by field_simp
  have hCoreOpen : ∀ᶠ n in f, ∀ i ∈ L, i ∈ (d n).list ∧ (d n).angle i = Real.pi / 2 :=
    (Filter.eventually_all_finset L).mpr fun i hi => hangles i (hv i hi)
  have hWindow : l / 2 ≤ 2 * u := by linarith only [hl, hlu]
  have hUpper : ∀ᶠ n in f, statRate (d n) < alpha F + ε / 8 :=
    (tendsto_order.mp hstat).2 _ (by linarith only [hbudget])
  filter_upwards [hCoreOpen, hmask (l / 2) (2 * u) (by positivity) hWindow,
    tendsto_atTop.mp hD D, hUpper] with n hlist hσ hrad hupper
  have hL : L ⊆ (d n).list := fun _ hi => (hlist _ hi).1
  have hcl := (abs_le.mp (hready (restrictTaper (d n) L hL) rfl hrad)).1
  intro ρ hρ
  have hρpos : 0 < ρ := by linarith only [hρ.1]
  have hρlow : (1 : ℝ) / 2 ≤ ρ := by linarith only [hρ.1]
  have hρhigh : ρ ≤ 2 := by linarith only [hρ.2]
  have hρpow : (1 : ℝ) / 2 ≤ ρ ^ 2 := by nlinarith only [hρ.1, sq_nonneg (ρ - 0.97)]
  have ho (i : Multiplet) (hi : i ∈ L) (z : ℝ) (hz : z ∈ Icc l u) :
      amplitudeOpen (d n) i (z / ρ) = 1 := by
    have hband : z / ρ ∈ Icc (l / 2) (2 * u) := by
      refine ⟨(div_le_div_of_nonneg_left hl.le hρpos hρhigh).trans
        (div_le_div_of_nonneg_right hz.1 hρpos.le), ?_⟩
      calc
        z / ρ ≤ u / ρ := div_le_div_of_nonneg_right hz.2 hρpos.le
        _ ≤ u / (1 / 2 : ℝ) := div_le_div_of_nonneg_left (hl.le.trans hlu) (by norm_num) hρlow
        _ = 2 * u := by ring
    rw [amplitudeOpen, hσ _ hband, (hlist i hi).2, Real.sin_pi_div_two, mul_one]
  have hb := loss_bounds (d n) L hL hρpos hl ho
  have hr : statRate (d n) - ρ ^ 2 * accepted (d n) ρ ≤ ε / 2 := by
    linarith only [hb.2, hcost, hupper, hcl, hcore]
  have he : accepted (d n) ρ ≤ statRate (d n) / ρ ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hb.1])
  rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
  calc
    _ = (statRate (d n) - ρ ^ 2 * accepted (d n) ρ) / ρ ^ 2 := by field_simp
    _ ≤ (ε / 2) / ρ ^ 2 := div_le_div_of_nonneg_right hr (by positivity)
    _ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hρpow)])

/-- The enlarged physical aperture plateau eventually contains every fixed
compact positive band. -/
theorem aperture_enlarged_plateau_cofinal {l u : ℝ} (hl : 0 < l) :
    ∀ᶠ c : ℝ in atTop, Icc l u ⊆ enlargedPlateau c := by
  have hg : Tendsto growth atTop atTop :=
    tendsto_atTop_add_const_left atTop (2 : ℝ)
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left atTop (Real.exp (Real.exp 1)) tendsto_id)))
  have hw : Tendsto (fun c : ℝ => (5 / 4 : ℝ) * (growth c)^6) atTop atTop :=
    ((tendsto_pow_atTop (n := 6) (by decide)).comp hg).const_mul_atTop (by norm_num)
  filter_upwards [hw.eventually_ge_atTop l⁻¹, hw.eventually_ge_atTop u] with c hlow hupper
  intro k hk
  refine ⟨?_, hk.2.trans hupper⟩
  exact ((inv_anti₀ (inv_pos.mpr hl) hlow).trans_eq (inv_inv l)).trans hk.1

/-- Accuracy for the actual frequency prescription, using its enlarged plateau
as supplied by the aperture construction. -/
theorem aperture_accuracy_on_enlarged_plateau (F : Barrier) (d : ℝ → Taper)
    (hD : Tendsto (fun c => (d c).D) atTop atTop)
    (hremove : Tendsto (fun c => statRate (d c) - finiteRate F (d c).list) atTop (𝓝 0))
    (hangles : ∀ i : Multiplet, validMode i.1 i.2 →
      ∀ᶠ c in atTop, i ∈ (d c).list ∧ (d c).angle i = Real.pi / 2)
    (hσ : ∀ c > (0 : ℝ), ∀ k ∈ enlargedPlateau c, (d c).σ k = 1) :
    Tendsto (fun c => statRate (d c)) atTop (𝓝 (alpha F)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ c in atTop, discrepancy (d c) ε := by
  refine aperture_accuracy F d hD hremove hangles fun l u hl _ => ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), aperture_enlarged_plateau_cofinal (u := u) hl]
    with c hc hband k hk
  exact hσ c hc k (hband hk)

/-- Once the full rate lies strictly below the canonical cap, absolute
accuracy also gives the required eventual relative discrepancy. -/
theorem aperture_rate_margin (F : Barrier) {I : Type*} {f : Filter I} {d : I → Taper}
    (hα : alpha F < 0.0001)
    (hstat : Tendsto (fun n => statRate (d n)) f (𝓝 (alpha F)))
    (hdisc : ∀ ε > (0 : ℝ), ∀ᶠ n in f, discrepancy (d n) ε) :
    ∃ u > (0 : ℝ), ∀ᶠ n in f,
      statRate (d n) ∈ Ioo u 0.0001 ∧ discrepancy (d n) (0.0001 * statRate (d n)) := by
  have ha := alpha_pos F
  let u := alpha F / 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hU : u < alpha F := by dsimp [u]; linarith only [ha]
  refine ⟨u, hu, ?_⟩
  filter_upwards [(tendsto_order.mp hstat).1 _ hU, (tendsto_order.mp hstat).2 _ hα,
    hdisc (0.0001 * u) (by positivity)] with n hlo hhi hd
  exact ⟨⟨hlo, hhi⟩, fun ρ hρ => (hd ρ hρ).trans (by gcongr)⟩

end QG.Scalar.Barriers
