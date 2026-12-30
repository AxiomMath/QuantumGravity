import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPhase

/-! The marked phase still decays against bounded factors constant along positive rays. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private dilation_average_change from QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
open private cis_integral_tendsto from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
open private split_phase_integrable from QG.Scalar.Scattering.Clustering.FieldSplitSector
open private fastTree_energy_escape from QG.Scalar.Scattering.Trees.Expansion.FastTreePhase
open private sumLeg sumLeg_surjective sumLeg_witness
  crossLeg crossLeg_surjective crossLeg_witness from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPhase

private theorem softMarkRay_fixed {n : ℕ} (e : ℕ → Shell n → ℝ)
    (he : ∀ j, Measurable (e j))
    (hd : ∀ j (r : ℝ), 0 < r → ∀ k, e j (r • k) = r * e j k)
    (hescape : ∀ᵐ k ∂volume, Tendsto (fun j => e j k) atTop (cocompact ℝ))
    {f : Shell n → ℂ} (hm : Measurable f) (hf : Integrable f)
    (u : ℕ → Shell n → ℂ) (hu : ∀ j, Measurable (u j))
    (hu₀ : ∀ j (r : ℝ), 0 < r → ∀ k, u j (r • k) = u j k)
    (hu₁ : ∀ j k, ‖u j k‖ ≤ 1) :
    Tendsto (fun j => ∫ k, cis (e j k) * (u j k * f k)) atTop (𝓝 0) := by
  let R := Ioo (1 : ℝ) 2
  let ν := volume.restrict R
  let N := Module.finrank ℝ (Shell n)
  let A (p : ℝ × Shell n) : ℂ := p.1 ^ N • f (p.1 • p.2)
  let G (j : ℕ) (p : ℝ × Shell n) := cis (e j p.2 * p.1) * A p
  let H (j : ℕ) (k : Shell n) := ∫ r, G j (r,k) ∂ν
  have hR : MeasurableSet R := measurableSet_Ioo
  have hpos : ∀ᵐ r ∂ν, 0 < r := by
    filter_upwards [ae_restrict_mem hR] with r hr
    exact zero_lt_one.trans hr.1
  have hA : Measurable A :=
    (measurable_fst.pow_const N).smul (hm.comp (measurable_fst.smul measurable_snd))
  have hAint : Integrable A (ν.prod volume) := by
    apply (integrable_prod_iff hA.aestronglyMeasurable).2
    constructor
    · filter_upwards [hpos] with r hr
      exact ((integrable_comp_smul_iff volume f hr.ne').2 hf).smul (r ^ N : ℝ)
    · have hc : Integrable (fun _ : ℝ => ∫ k, ‖f k‖) ν :=
        integrableOn_const measure_Ioo_lt_top.ne
      apply hc.congr
      filter_upwards [hpos] with r hr
      symm
      calc
        (∫ k, ‖A (r,k)‖) = ∫ k, r ^ N • ‖f (r • k)‖ := by
          simp only [A, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _), smul_eq_mul]
        _ = _ := dilation_average_change (fun k => ‖f k‖) hr
  have hcis (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hc : Continuous cis := by unfold cis; fun_prop
  have hG (j : ℕ) : Integrable (G j) (ν.prod volume) := by
    refine hAint.bdd_mul (c := 1) ?_ (.of_forall fun _ => (hcis _).le)
    exact (hc.measurable.comp
      (((he j).comp measurable_snd).mul measurable_fst)).aestronglyMeasurable
  have havg (j : ℕ) : (∫ k, u j k * H j k) = ∫ k, cis (e j k) * (u j k * f k) := by
    have hGU : Integrable (fun p : ℝ × Shell n => u j p.2 * G j p) (ν.prod volume) :=
      (hG j).bdd_mul (c := 1) ((hu j).comp measurable_snd).aestronglyMeasurable
        (.of_forall fun p => hu₁ j p.2)
    calc
      (∫ k, u j k * H j k) = ∫ k, ∫ r, u j k * G j (r,k) ∂ν := by
        simp only [H, integral_const_mul]
      _ = _ := by
        rw [← integral_prod_symm _ hGU, integral_prod _ hGU]
        have hinner : ∀ᵐ r ∂ν, (∫ k, u j k * G j (r,k)) =
            ∫ k, cis (e j k) * (u j k * f k) := by
          filter_upwards [hpos] with r hr
          calc
            _ = ∫ k, r ^ N • (cis (e j (r • k)) * (u j (r • k) * f (r • k))) := by
              apply integral_congr_ae
              refine .of_forall fun k => ?_
              simp only [G, A, hd j r hr, hu₀ j r hr, mul_comm (e j k) r, mul_smul_comm,
                mul_left_comm]
            _ = _ := dilation_average_change (fun k => cis (e j k) * (u j k * f k)) hr
        rw [integral_congr_ae hinner, integral_const]
        have hvol : ν.real univ = 1 := by
          rw [measureReal_def, show ν univ = volume R by simp [ν], Real.volume_Ioo]
          norm_num
        rw [hvol, one_smul]
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun j => H j k) atTop (𝓝 0) := by
    filter_upwards [hescape] with k hk
    have hneg : Tendsto (fun j => -e j k) atTop (cocompact ℝ) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff] at hk ⊢
      simpa only [Function.comp_def, norm_neg] using hk
    refine ((cis_integral_tendsto (R.indicator (fun r => A (r,k)))).comp hneg).congr fun j => ?_
    change (∫ r, cis (-(-e j k * r)) * R.indicator (fun r => A (r,k)) r) = ∫ r in R, G j (r,k)
    rw [← integral_indicator hR]
    apply integral_congr_ae
    refine .of_forall fun r => ?_
    by_cases hr : r ∈ R <;> simp [G, hr]
  have hH (j : ℕ) : Integrable (H j) := (hG j).integral_prod_right
  have hNorm : Tendsto (fun j => ∫ k, ‖H j k‖) atTop (𝓝 0) := by
    rw [← integral_zero (Shell n) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun k => ∫ r, ‖A (r,k)‖ ∂ν)
      (fun j => (hH j).norm.aestronglyMeasurable) hAint.integral_norm_prod_right ?_ ?_
    · intro j
      refine .of_forall fun k => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc
        ‖H j k‖ ≤ ∫ r, ‖G j (r,k)‖ ∂ν := norm_integral_le_integral_norm _
        _ = ∫ r, ‖A (r,k)‖ ∂ν := by simp only [G, norm_mul, hcis, one_mul]
    · filter_upwards [hlim] with k hk
      simpa only [norm_zero] using hk.norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hNorm
  rw [← havg j]
  calc
    _ ≤ ∫ k, ‖u j k * H j k‖ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae
      ((hH j).bdd_mul (c := 1) (hu j).aestronglyMeasurable (.of_forall (hu₁ j))).norm
      (hH j).norm (.of_forall fun k => by
        change ‖u j k * H j k‖ ≤ ‖H j k‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hu₁ j k))

private theorem softMarkRay_convergent {n : ℕ} (e : ℕ → Shell n → ℝ)
    (he : ∀ j, Measurable (e j))
    (hd : ∀ j (r : ℝ), 0 < r → ∀ k, e j (r • k) = r * e j k)
    (hescape : ∀ᵐ k ∂volume, Tendsto (fun j => e j k) atTop (cocompact ℝ))
    (f : ℕ → Shell n → ℂ) (hf : ∀ j, AEMeasurable (f j) volume)
    {M : Shell n → ℝ} (hM : Integrable M) (hb : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    {g₀ : Shell n → ℂ} (hlim₀ : ∀ᵐ k ∂volume, Tendsto (fun j => f j k) atTop (𝓝 (g₀ k)))
    (u : ℕ → Shell n → ℂ) (hu : ∀ j, Measurable (u j))
    (hu₀ : ∀ j (r : ℝ), 0 < r → ∀ k, u j (r • k) = u j k)
    (hu₁ : ∀ j k, ‖u j k‖ ≤ 1) :
    Tendsto (fun j => ∫ k, cis (e j k) * (u j k * f j k)) atTop (𝓝 0) := by
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf j).aestronglyMeasurable) hlim₀
  let g := hgm.mk g₀
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun j => f j k) atTop (𝓝 (g k)) := by
    filter_upwards [hlim₀, hgm.ae_eq_mk] with k hk heq
    change g₀ k = g k at heq
    rw [← heq]
    exact hk
  have hgb : ∀ᵐ k ∂volume, ‖g k‖ ≤ M k := by
    filter_upwards [hlim, ae_all_iff.mpr hb] with k hk hb
    exact le_of_tendsto hk.norm (.of_forall hb)
  have hg : Integrable g := hM.mono' hgm.measurable_mk.aestronglyMeasurable hgb
  let E (j : ℕ) (k : Shell n) := cis (e j k) * (u j k * (f j k - g k))
  have hcis (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hfi (j : ℕ) : Integrable (f j) := hM.mono' (hf j).aestronglyMeasurable (hb j)
  have hE (j : ℕ) : Integrable (E j) := split_phase_integrable (he j)
    (((hfi j).sub hg).bdd_mul (c := 1) (hu j).aestronglyMeasurable (.of_forall (hu₁ j)))
  have hEb (j : ℕ) : ∀ᵐ k ∂volume, ‖E j k‖ ≤ 2*M k := by
    filter_upwards [hb j, hgb] with k hfk hgk
    simp only [E, norm_mul, hcis, one_mul, two_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu₁ j k)).trans
      ((norm_sub_le _ _).trans (add_le_add hfk hgk))
  have hElim : ∀ᵐ k ∂volume, Tendsto (fun j => E j k) atTop (𝓝 0) := by
    filter_upwards [hlim] with k hk
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hdist : Tendsto (fun j => ‖f j k-g k‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hk
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hdist
    simp only [E, norm_mul, hcis, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu₁ j k)
  have herr : Tendsto (fun j => ∫ k, E j k) atTop (𝓝 0) := by
    rw [← integral_zero (Shell n) ℂ]
    exact tendsto_integral_of_dominated_convergence (fun k => 2*M k)
      (fun j => (hE j).aestronglyMeasurable) (hM.const_mul 2) hEb hElim
  have hfixed := softMarkRay_fixed e he hd hescape hgm.measurable_mk hg u hu hu₀ hu₁
  have hsum := herr.add hfixed
  rw [add_zero] at hsum
  refine hsum.congr fun j => ?_
  rw [← integral_add (hE j) (split_phase_integrable (he j)
    (hg.bdd_mul (c := 1) (hu j).aestronglyMeasurable (.of_forall (hu₁ j))))]
  apply integral_congr_ae
  exact .of_forall fun k => by dsimp only [E]; ring

private theorem softMarkRay_weight_subseq {ι : Type} [Fintype ι] {n : ℕ}
    (Q : ι → Shell n →ₗ[ℝ] Space3) (hs : ∀ i, Function.Surjective (Q i))
    (hw : ∀ {w : ι → ℝ}, w ≠ 0 → ∃ v, (∑ i, w i * ‖Q i v‖) ≠ 0)
    (W : ℕ → ι → ℝ) (hW : Tendsto (fun j => ‖W j‖) atTop atTop) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ᵐ k : Shell n ∂volume,
      Tendsto (fun j => ∑ i, W (a j) i * ‖Q i k‖) atTop (cocompact ℝ) := by
  let r (j : ℕ) := max 1 ‖W j‖
  let V (j : ℕ) : ι → ℝ := (r j)⁻¹ • W j
  have hr (j : ℕ) : 0 < r j := zero_lt_one.trans_le (le_max_left _ _)
  have hUnit : ∀ᶠ j in atTop, ‖V j‖ = 1 := by
    filter_upwards [hW.eventually_ge_atTop 1] with j hj
    dsimp only [V, r]
    rw [max_eq_right hj]
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp (zero_lt_one.trans_le hj))
  have hBall : ∀ᶠ j in atTop, V j ∈ Metric.closedBall (0 : ι → ℝ) 1 := by
    filter_upwards [hUnit] with j hj
    simpa only [Metric.mem_closedBall, dist_zero_right, hj] using (le_rfl : (1 : ℝ) ≤ 1)
  obtain ⟨w, _, a, ha, hV⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) 1).tendsto_subseq' hBall.frequently
  have hwNorm : ‖w‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hV.norm tendsto_const_nhds (ha.tendsto_atTop.eventually hUnit)
  have hwNe : w ≠ 0 := by
    intro h
    simp [h] at hwNorm
  have hCoord (i : ι) : Tendsto (fun j => V (a j) i) atTop (𝓝 (w i)) :=
    ((continuous_apply i).tendsto w).comp hV
  have hScale : Tendsto (fun j => r (a j)) atTop atTop :=
    (tendsto_atTop_mono (fun j => le_max_right 1 ‖W j‖) hW).comp ha.tendsto_atTop
  refine ⟨a, ha, ?_⟩
  have hPhase (j : ℕ) (k : Shell n) :
      r (a j) * (∑ i, V (a j) i * ‖Q i k‖) = ∑ i, W (a j) i * ‖Q i k‖ := by
    have hRecover : r (a j) • V (a j) = W (a j) := smul_inv_smul₀ (hr _).ne' _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : r (a j) * V (a j) i = W (a j) i := congrFun hRecover i
    rw [← mul_assoc, hi]
  simpa only [Function.comp_apply, hPhase] using
    (fastTree_energy_escape Q hs (V ∘ a) w hCoord (hw hwNe) (r ∘ a) hScale)

private theorem softMarkRay_weights {ι : Type} [Fintype ι]
    (Q : ι → Shell 4 →ₗ[ℝ] Space3) (hs : ∀ i, Function.Surjective (Q i))
    (hw : ∀ {w : ι → ℝ}, w ≠ 0 → ∃ v, (∑ i, w i * ‖Q i v‖) ≠ 0)
    (W : ℕ → ι → ℝ) (hW : Tendsto (fun j => ‖W j‖) atTop atTop)
    (f : ℕ → Shell 4 → ℂ) (hf : FastTreeMoving f)
    {M : Shell 4 → ℝ} (hM : Integrable M) (hb : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (u : ℕ → Shell 4 → ℂ) (hu : ∀ j, Measurable (u j))
    (hu₀ : ∀ j (r : ℝ), 0 < r → ∀ k, u j (r • k) = u j k)
    (hu₁ : ∀ j k, ‖u j k‖ ≤ 1) :
    Tendsto (fun j => ∫ k, cis (∑ i, W j i * ‖Q i k‖) * (u j k * f j k)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro b hbTop
  obtain ⟨s, _, hbs⟩ := strictMono_subseq_of_tendsto_atTop hbTop
  obtain ⟨a, ha, he⟩ := softMarkRay_weight_subseq Q hs hw (W ∘ b ∘ s) (hW.comp hbs.tendsto_atTop)
  obtain ⟨r, hr, g, hg⟩ := hf.subseq (b ∘ s ∘ a) (hbs.comp ha)
  let m := b ∘ s ∘ a ∘ r
  let e (j : ℕ) (k : Shell 4) := ∑ i, W (m j) i * ‖Q i k‖
  have heM (j : ℕ) : Measurable (e j) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (Q i).continuous_of_finiteDimensional.norm).measurable
  have hd (j : ℕ) (R : ℝ) (hR : 0 < R) (k : Shell 4) : e j (R • k) = R * e j k := by
    simp only [e, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hescape : ∀ᵐ k ∂volume, Tendsto (fun j => e j k) atTop (cocompact ℝ) :=
    he.mono fun _ hk => hk.comp hr.tendsto_atTop
  refine ⟨s ∘ a ∘ r, ?_⟩
  exact softMarkRay_convergent e heM hd hescape (f ∘ m) (fun j => hf.measurable (m j))
    hM (fun j => hb (m j)) hg (u ∘ m) (fun j => hu (m j)) (fun j => hu₀ (m j)) (fun j => hu₁ (m j))

/-- Both marked phases decay with an arbitrary measurable contractive factor
that is constant under positive dilation of the four momenta. -/
theorem softMark_ray_phase (cross : Bool) (r s : ℕ → ℝ)
    (hr : Tendsto (fun j => |r j|) atTop atTop) (f : ℕ → Shell 4 → ℂ)
    (hf : FastTreeMoving f) {M : Shell 4 → ℝ} (hM : Integrable M)
    (hb : ∀ j, ∀ᵐ k ∂volume, ‖f j k‖ ≤ M k)
    (u : ℕ → Shell 4 → ℂ) (hu : ∀ j, Measurable (u j))
    (hu₀ : ∀ j (r : ℝ), 0 < r → ∀ k, u j (r • k) = u j k)
    (hu₁ : ∀ j k, ‖u j k‖ ≤ 1) :
    Tendsto (fun j => ∫ k : Shell 4,
      cis (softMarkPhase cross (r j) (s j) ![k 0,k 1] (k 2) -
        softMarkPhase cross (r j) (s j) ![k 0,k 1] (k 3)) * (u j k * f j k)) atTop (𝓝 0) := by
  cases cross with
  | false =>
    let W (j : ℕ) : Fin 4 → ℝ := ![-r j,-r j,r j,r j]
    have hW : Tendsto (fun j => ‖W j‖) atTop atTop := tendsto_atTop_mono (fun j => by
      convert norm_le_pi_norm (W j) 0 using 1
      change |r j| = ‖-r j‖
      rw [norm_neg, Real.norm_eq_abs]) hr
    have hPhase (j : ℕ) (k : Shell 4) :
        (∑ i, W j i * ‖sumLeg i k‖) =
          softMarkPhase false (r j) (s j) ![k 0,k 1] (k 2) -
            softMarkPhase false (r j) (s j) ![k 0,k 1] (k 3) := by
      rw [Fin.sum_univ_four]
      change -r j * ‖k 2‖ + -r j * ‖k 0 + k 1 - k 2‖ +
        r j * ‖k 3‖ + r j * ‖k 0 + k 1 - k 3‖ =
          -r j * (‖k 2‖ + ‖k 0 + k 1 - k 2‖) -
            -r j * (‖k 3‖ + ‖k 0 + k 1 - k 3‖)
      ring
    simpa only [hPhase] using softMarkRay_weights sumLeg sumLeg_surjective sumLeg_witness
      W hW f hf hM hb u hu hu₀ hu₁
  | true =>
    let W (j : ℕ) : Fin 6 → ℝ := ![-r j,r j - s j,-s j,r j,s j - r j,s j]
    have hW : Tendsto (fun j => ‖W j‖) atTop atTop := tendsto_atTop_mono (fun j => by
      convert norm_le_pi_norm (W j) 0 using 1
      change |r j| = ‖-r j‖
      rw [norm_neg, Real.norm_eq_abs]) hr
    have hPhase (j : ℕ) (k : Shell 4) :
        (∑ i, W j i * ‖crossLeg i k‖) =
          softMarkPhase true (r j) (s j) ![k 0,k 1] (k 2) -
            softMarkPhase true (r j) (s j) ![k 0,k 1] (k 3) := by
      rw [Fin.sum_univ_six]
      change -r j * ‖k 2 + k 1‖ + (r j - s j) * ‖k 2‖ + -s j * ‖k 0 - k 2‖ +
        r j * ‖k 3 + k 1‖ + (s j - r j) * ‖k 3‖ + s j * ‖k 0 - k 3‖ =
          (-r j * (‖k 2 + k 1‖ - ‖k 2‖) - s j * (‖k 2‖ + ‖k 0 - k 2‖)) -
            (-r j * (‖k 3 + k 1‖ - ‖k 3‖) - s j * (‖k 3‖ + ‖k 0 - k 3‖))
      ring
    simpa only [hPhase] using softMarkRay_weights crossLeg crossLeg_surjective crossLeg_witness
      W hW f hf hM hb u hu hu₀ hu₁

end QG.Scalar.Scattering
