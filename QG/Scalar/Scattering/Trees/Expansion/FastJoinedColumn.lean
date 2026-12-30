import QG.Scalar.Scattering.Trees.Expansion.FastJoinedPhase

/-! Strong decay of the joined oscillatory column with moving coefficients. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Canonical.LogMass
open private joinedEnergy measurable_joinedEnergy joinedPhase_norm from
  QG.Scalar.Scattering.Trees.Expansion.FastJoinedPhase

private theorem joinedColumn_measurable_cis {Y : Type*} [MeasurableSpace Y] {e : Y → ℝ}
    (he : Measurable e) : Measurable (fun y => cis (e y)) :=
  (show Continuous cis by unfold cis; fun_prop).measurable.comp he

private theorem joinedColumn_fibre_limit (P : Space3) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (cocompact ℝ)) (a : ℕ → ℝ) {f : ℕ → Space3 → ℂ}
    {g : Space3 → ℂ} {M : Space3 → ℝ}
    (hf : ∀ n, Integrable (f n)) (hg : Integrable g) (hM : Integrable M)
    (hfM : ∀ n, ∀ᵐ k ∂volume, ‖f n k‖ ≤ M k) (hgM : ∀ᵐ k ∂volume, ‖g k‖ ≤ M k)
    (hfg : ∀ᵐ k ∂volume, Tendsto (fun n => f n k) atTop (𝓝 (g k))) :
    Tendsto (fun n => ∫ k, cis (t n * joinedEnergy P k + a n) * f n k) atTop (𝓝 0) := by
  let W (n : ℕ) (k : Space3) := cis (t n * joinedEnergy P k + a n)
  have hW (n : ℕ) : Measurable (W n) :=
    joinedColumn_measurable_cis (((measurable_joinedEnergy P).const_mul _).add_const _)
  have hWnorm (n : ℕ) (k : Space3) : ‖W n k‖ = 1 := joinedPhase_norm _
  have hWi (n : ℕ) {u : Space3 → ℂ} (hu : Integrable u) :
      Integrable (fun k => W n k * u k) :=
    hu.bdd_mul (hW n).aestronglyMeasurable (.of_forall fun k => (hWnorm n k).le)
  have htneg : Tendsto (fun n => -t n) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff] at ht ⊢
    change Tendsto (fun n => ‖t n‖) atTop atTop at ht
    change Tendsto (fun n => ‖-t n‖) atTop atTop
    simpa only [norm_neg] using ht
  have hfactor (n : ℕ) : (∫ k, W n k * g k) =
      cis (a n) * ∫ k, g k * cis (-(-t n * joinedEnergy P k)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun k => by
      simp only [W, neg_mul, neg_neg, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring)
  have hfixed : Tendsto (fun n => ∫ k, W n k * g k) atTop (𝓝 0) := by
    have h := (fieldOrbit_tendsto_of_ac (measurable_joinedEnergy P) (fastJoined_ac P) g hg).comp htneg
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [hfactor, Function.comp_apply, norm_mul, joinedPhase_norm, one_mul] using
      tendsto_zero_iff_norm_tendsto_zero.mp h
  let D (n : ℕ) (k : Space3) := W n k * (f n k - g k)
  have hDi (n : ℕ) : Integrable (D n) := hWi n ((hf n).sub hg)
  have herror : Tendsto (fun n => ∫ k, D n k) atTop (𝓝 0) := by
    rw [← integral_zero Space3 ℂ]
    refine tendsto_integral_of_dominated_convergence (fun k => 2 * M k)
      (fun n => (hDi n).aestronglyMeasurable) (hM.const_mul 2) (fun n => ?_) ?_
    · filter_upwards [hfM n, hgM] with k hk hkg
      simp only [D, norm_mul, hWnorm, one_mul, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hk hkg)
    · filter_upwards [hfg] with k hk
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [D, norm_mul, hWnorm, one_mul] using tendsto_iff_norm_sub_tendsto_zero.mp hk
  have h := herror.add hfixed
  simp only [zero_add] at h
  refine h.congr fun n => ?_
  rw [← integral_add (hDi n) (hWi n hg)]
  exact integral_congr_ae (.of_forall fun k => by dsimp only [D]; ring)

/-- An integrable majorant with an (L^2) momentum marginal yields strong
joined-column decay when every subsequence admits a pointwise a.e. limit
along a further subsequence. -/
theorem fastJoined_L2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {P : X → Space3} (hP : Measurable P) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (cocompact ℝ)) {a : ℕ → X → ℝ} (ha : ∀ n, Measurable (a n))
    {f : ℕ → X × Space3 → ℂ} (hf : ∀ n, AEMeasurable (f n) (μ.prod volume))
    {M : X × Space3 → ℝ} (hM : Integrable M (μ.prod volume))
    (hbound : ∀ n, ∀ᵐ z ∂μ.prod volume, ‖f n z‖ ≤ M z)
    (hMarginal : MemLp (fun x => ∫ k : Space3, M (x, k)) 2 μ)
    (hsub : ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ g : X × Space3 → ℂ, ∀ᵐ z ∂μ.prod volume,
        Tendsto (fun n => f (s (r n)) z) atTop (𝓝 (g z))) :
    let B (n : ℕ) (x : X) := ∫ k : Space3,
      cis (t n * (‖k‖ + ‖P x - k‖) + a n x) * f n (x, k)
    (∀ n, MemLp (B n) 2 μ) ∧ Tendsto (fun n => ∫ x, ‖B n x‖^2 ∂μ) atTop (𝓝 0) := by
  intro B
  let W (n : ℕ) (z : X × Space3) := cis (t n * joinedEnergy (P z.1) z.2 + a n z.1)
  let L (x : X) := ∫ k : Space3, M (x, k)
  have hW (n : ℕ) : Measurable (W n) := by
    have hE : Measurable (fun z : X × Space3 => joinedEnergy (P z.1) z.2) :=
      measurable_snd.norm.add (((hP.comp measurable_fst).sub measurable_snd).norm)
    exact joinedColumn_measurable_cis ((hE.const_mul _).add ((ha n).comp measurable_fst))
  have hfi (n : ℕ) : Integrable (f n) (μ.prod volume) :=
    hM.mono' (hf n).aestronglyMeasurable (hbound n)
  have hF (n : ℕ) : Integrable (fun z => W n z * f n z) (μ.prod volume) :=
    (hfi n).bdd_mul (hW n).aestronglyMeasurable
      (.of_forall fun _ => (joinedPhase_norm _).le)
  have hBm (n : ℕ) : AEStronglyMeasurable (B n) μ :=
    (hF n).aestronglyMeasurable.integral_prod_right'
  have hBm_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖B n x‖ ≤ L x := by
    filter_upwards [(hF n).prod_right_ae, hM.prod_right_ae,
      Measure.ae_ae_of_ae_prod (hbound n)] with x hFx hMx hbx
    change ‖∫ k : Space3, W n (x,k) * f n (x,k)‖ ≤ L x
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hFx.norm hMx ?_)
    exact hbx.mono fun k hk => by simpa only [norm_mul, W, joinedPhase_norm, one_mul] using hk
  refine ⟨fun n => hMarginal.mono' (hBm n) (hBm_bound n), ?_⟩
  by_contra hno
  obtain ⟨U, hU, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp hno
  obtain ⟨s, hs, hsbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨r, hr, g, hlim⟩ := hsub s hs
  let m := s ∘ r
  have hm : Tendsto m atTop atTop := (hs.comp hr).tendsto_atTop
  have hg_bound : ∀ᵐ z ∂μ.prod volume, ‖g z‖ ≤ M z := by
    filter_upwards [hlim, ae_all_iff.mpr fun n => hbound (m n)] with z hz hMz
    exact le_of_tendsto hz.norm (.of_forall hMz)
  have hg : Integrable g (μ.prod volume) := hM.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf (m n)).aestronglyMeasurable) hlim)
    hg_bound
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => B (m n) x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr fun n => (hfi (m n)).prod_right_ae, hg.prod_right_ae,
      hM.prod_right_ae, ae_all_iff.mpr fun n => Measure.ae_ae_of_ae_prod (hbound (m n)),
      Measure.ae_ae_of_ae_prod hg_bound, Measure.ae_ae_of_ae_prod hlim]
      with x hfx hgx hMx hfbx hgbx hlimx
    exact joinedColumn_fibre_limit (P x) (ht.comp hm) (fun n => a (m n) x)
      hfx hgx hMx hfbx hgbx hlimx
  have hsq : Tendsto (fun n => ∫ x, ‖B (m n) x‖^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖L x‖^2)
      (fun n => (hBm (m n)).norm.pow 2) (hMarginal.integrable_norm_pow (by decide))
      (fun n => (hBm_bound (m n)).mono fun x hx => ?_) ?_
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (Real.le_norm_self _)) 2
    · exact hpoint.mono fun x hx => by
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hx.norm.pow 2
  obtain ⟨n, hn⟩ := (hsq.eventually_mem hU).exists
  exact hsbad (r n) hn

end QG.Scalar.Scattering
