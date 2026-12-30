import QG.Scalar.Scattering.Clustering.ClusterReplace
import QG.Scalar.Scattering.Clustering.ClusterUniformIntegral

/-! Angular decay against bounded moving output tests in a factored collision pairing. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem clusterMixedIntegral_ratio (P : ℕ → Angle → ℂ) (f : Angle → ℂ)
    (g : ℕ → ℂ) (hI : ∀ m, Integrable (fun t => g m * f t) phaseTwo)
    (hlim : Integrable f phaseTwo →
      Tendsto (fun m => ∫ t, f t * P m t ∂phaseTwo) atTop (𝓝 0)) :
    Tendsto (fun m => ‖∫ t, (g m * f t) * P m t ∂phaseTwo‖ /
      ∫ t, ‖g m * f t‖ ∂phaseTwo) atTop (𝓝 0) := by
  by_cases hg : ∃ m, g m ≠ 0
  · obtain ⟨m₀, hm₀⟩ := hg
    have hf : Integrable f phaseTwo := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hm₀, one_mul] using (hI m₀).const_mul (g m₀)⁻¹
    let D : ℝ := ∫ t, ‖f t‖ ∂phaseTwo
    have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
    have hR (m : ℕ) :
        ‖∫ t, (g m * f t) * P m t ∂phaseTwo‖ / (∫ t, ‖g m * f t‖ ∂phaseTwo) ≤
          ‖∫ t, f t * P m t ∂phaseTwo‖ / D := by
      by_cases hm : g m = 0
      · simpa only [hm, zero_mul, integral_zero, norm_zero, zero_div] using
          div_nonneg (norm_nonneg (∫ t, f t * P m t ∂phaseTwo)) hD
      · simp only [mul_assoc, integral_const_mul, norm_mul]
        rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hm)]
    apply squeeze_zero (fun m => div_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) hR
    simpa only [norm_zero, zero_div] using (hlim hf).norm.div_const D
  · have hg₀ (m : ℕ) : g m = 0 := Classical.not_not.mp (fun hm => hg ⟨m, hm⟩)
    simp [hg₀]

private theorem clusterMixedIntegral_map {U V J : Type*} [MeasurableSpace U]
    [MeasurableSpace V] [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J]
    {μ : Measure V} {ν : Measure U} {R : U → V} {r : ℝ≥0∞}
    (hR : MeasurePreserving R ν (r • μ)) (hr : r ≠ ⊤)
    (f : V → J) (hf : Integrable f μ) :
    (∫ z, f (R z) ∂ν) = r.toReal • ∫ z, f z ∂μ := by
  have hm : AEStronglyMeasurable f (Measure.map R ν) := by
    rw [hR.map_eq]
    exact (hf.smul_measure hr).aestronglyMeasurable
  have h := integral_map hR.measurable.aemeasurable hm
  rw [hR.map_eq, integral_smul_measure] at h
  exact h.symm

variable {c : Constants} {x : Realized c} {a b n : ℕ}

local notation "X" => Shell n × (Shell (2+a) × Shell (2+b))
local notation "μ[" p "]" => Measure.prod (volume : Measure (Shell n)) (Packets.measure p (2+a) (2+b))

/-- A phase with decaying angular tests after resampling one pair
also decays against a bounded sequence of outgoing tests. -/
theorem clusterMixedIntegral_phase (p : Packets x) (P : ℕ → X → ℂ)
    (hP : ∀ m, Measurable (P m)) (hPNorm : ∀ m z, ‖P m z‖ = 1)
    (hresample : ∃ σ : Equiv.Perm (Fin (2+a)), ∀ᵐ z ∂μ[p],
      ∀ f : Angle → ℂ, Integrable f phaseTwo →
        Tendsto (fun m => ∫ t : Angle, f t * P m (clusterReplace σ (z,t)) ∂phaseTwo)
          atTop (𝓝 0))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E → X → ℂ) (hI : ∀ u, Integrable (T u) μ[p])
    (ha : ∀ u v, T (u + v) =ᵐ[μ[p]] T u + T v)
    (hs : ∀ u v, T (u - v) =ᵐ[μ[p]] T u - T v)
    {K : ℝ} (hT : ∀ u, (∫ z, ‖T u z‖ ∂μ[p]) ≤ K * ‖u‖)
    (F : X → ℂ) (G : E → Shell n → Shell (2+b) → ℂ)
    (hform : ∀ u z, T u z = G u z.1 z.2.2 * F z)
    (v : ℕ → E) {B : ℝ} (hv : ∀ m, ‖v m‖ ≤ B) :
    Tendsto (fun m => ∫ z, T (v m) z * P m z ∂μ[p]) atTop (𝓝 0) := by
  let : SigmaFinite (p.measure (2+a) (2+b)) :=
    conservation_sigmaFinite (p.coarea _ _ (by omega) (by omega))
  obtain ⟨σ, hσ⟩ := hresample
  let μ := μ[p]
  let ν := μ.prod phaseTwo
  let R : X × Angle → X := clusterReplace σ
  let M : ℝ := (phaseTwo univ).toReal
  have hM : 0 < M := by
    change 0 < phaseTwo.real univ
    rw [phaseTwo_real_univ_eq]
    positivity
  have hR : MeasurePreserving R ν ((phaseTwo univ) • μ) :=
    clusterReplace_measurePreserving p σ
  have hMass := measure_ne_top phaseTwo univ
  let S (u : E) : X × Angle → ℂ := T u ∘ R
  have hSI (u : E) : Integrable (S u) ν :=
    hR.integrable_comp_of_integrable ((hI u).smul_measure hMass)
  have hSA (u w : E) : S (u+w) =ᵐ[ν] S u + S w :=
    hR.quasiMeasurePreserving.ae (Measure.ae_smul_measure (ha u w) (phaseTwo univ))
  have hSS (u w : E) : S (u-w) =ᵐ[ν] S u - S w :=
    hR.quasiMeasurePreserving.ae (Measure.ae_smul_measure (hs u w) (phaseTwo univ))
  have hST (u : E) : (∫ z, ‖S u z‖ ∂ν) ≤ (M*K) * ‖u‖ := by
    change (∫ z, (fun t => ‖T u t‖) (R z) ∂ν) ≤ _
    rw [clusterMixedIntegral_map hR hMass _ (hI u).norm, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT u) hM.le
  let Q (m : ℕ) (z : X) : ℂ := T (v m) z * P m z
  have hQ (m : ℕ) : Integrable (Q m) μ :=
    (hI (v m)).mono ((hI (v m)).aestronglyMeasurable.mul (hP m).aestronglyMeasurable)
      (.of_forall fun z => by simp only [Q, norm_mul, hPNorm, mul_one, le_refl])
  have hQR (m : ℕ) : Integrable (Q m ∘ R) ν :=
    hR.integrable_comp_of_integrable ((hQ m).smul_measure hMass)
  let A (m : ℕ) (z : X) : ℂ := ∫ t : Angle, Q m (R (z,t)) ∂phaseTwo
  let D (m : ℕ) (z : X) : ℝ := ∫ t : Angle, ‖S (v m) (z,t)‖ ∂phaseTwo
  let e (m : ℕ) (z : X) := ‖A m z‖ / D m z
  have he (m : ℕ) : AEStronglyMeasurable (e m) μ :=
    (((hQR m).aestronglyMeasurable.integral_prod_right').norm.aemeasurable.div
      ((hSI (v m)).aestronglyMeasurable.norm.integral_prod_right').aemeasurable).aestronglyMeasurable
  have hD (m : ℕ) (z : X) : 0 ≤ D m z := integral_nonneg fun _ => norm_nonneg _
  have hAD (m : ℕ) (z : X) : ‖A m z‖ ≤ D m z := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t => ?_))
    simp only [Q, S, Function.comp_apply, norm_mul, hPNorm, mul_one]
  have hb (m : ℕ) (z : X) : e m z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (norm_nonneg _) (hD m z), ?_⟩
    by_cases h : D m z = 0
    · simp [e, h]
    · exact (div_le_one ((hD m z).lt_of_ne' h)).mpr (hAD m z)
  have heD (m : ℕ) (z : X) : e m z * D m z = ‖A m z‖ := by
    by_cases h : D m z = 0
    · rw [h, mul_zero]
      exact (norm_nonneg _).antisymm ((hAD m z).trans_eq h)
    · exact div_mul_cancel₀ _ h
  have hISections : ∀ᵐ z ∂μ, ∀ m : ℕ,
      Integrable (fun t : Angle => S (v m) (z,t)) phaseTwo :=
    ae_all_iff.mpr fun m => (hSI (v m)).prod_right_ae
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun m => e m z) atTop (𝓝 0) := by
    filter_upwards [hσ, hISections] with z hz hzI
    let f (t : Angle) := F (R (z,t))
    let g (m : ℕ) := G (v m) z.1 z.2.2
    have hf (m : ℕ) (t : Angle) : S (v m) (z,t) = g m * f t := hform _ _
    have hfi (m : ℕ) : Integrable (fun t => g m * f t) phaseTwo :=
      (hzI m).congr (.of_forall (hf m))
    have hFibre : Integrable f phaseTwo →
        Tendsto (fun m => ∫ t, f t * P m (R (z,t)) ∂phaseTwo) atTop (𝓝 0) := hz f
    have ht := clusterMixedIntegral_ratio (fun m t => P m (R (z,t))) f g hfi hFibre
    have hA (m : ℕ) : A m z = ∫ t, (g m * f t) * P m (R (z,t)) ∂phaseTwo :=
      integral_congr_ae (.of_forall fun t => congrArg (· * P m (R (z,t))) (hf m t))
    have hD' (m : ℕ) : D m z = ∫ t, ‖g m * f t‖ ∂phaseTwo :=
      integral_congr_ae (.of_forall fun t => congrArg norm (hf m t))
    simpa only [e, hA, hD'] using ht
  let e' (m : ℕ) (z : X × Angle) := e m z.1
  have he' (m : ℕ) : AEStronglyMeasurable (e' m) ν := (he m).comp_fst
  have hb' (m : ℕ) : ∀ᵐ z ∂ν, e' m z ∈ Icc (0 : ℝ) 1 := .of_forall fun z => hb m z.1
  have hlim' : ∀ᵐ z ∂ν, Tendsto (fun m => e' m z) atTop (𝓝 0) :=
    Measure.quasiMeasurePreserving_fst.ae hlim
  have hU := clusterUniformIntegral_tendsto S hSI hSA hSS hST e' he' hb' hlim' v hv
  have hW (m : ℕ) : Integrable (fun z => e' m z * ‖S (v m) z‖) ν := by
    apply (hSI (v m)).norm.mono' ((he' m).mul (hSI (v m)).aestronglyMeasurable.norm)
    filter_upwards [hb' m] with z hz
    change ‖e' m z * ‖S (v m) z‖‖ ≤ ‖S (v m) z‖
    rw [Real.norm_of_nonneg (mul_nonneg hz.1 (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  have hCompare (m : ℕ) :
      M * ‖∫ z, Q m z ∂μ‖ ≤ ∫ z, e' m z * ‖S (v m) z‖ ∂ν := by
    calc
      _ = ‖∫ z, Q m (R z) ∂ν‖ := by
        rw [clusterMixedIntegral_map hR hMass _ (hQ m), norm_smul, Real.norm_of_nonneg hM.le]
      _ = ‖∫ z, A m z ∂μ‖ := congrArg norm (integral_prod _ (hQR m))
      _ ≤ ∫ z, ‖A m z‖ ∂μ := norm_integral_le_integral_norm _
      _ = _ := by
        rw [integral_prod _ (hW m)]
        apply integral_congr_ae
        exact .of_forall fun z => by
          change ‖A m z‖ = ∫ t, e m z * ‖S (v m) (z,t)‖ ∂phaseTwo
          rw [integral_const_mul]
          exact (heD m z).symm
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 hU (M*ε) (mul_pos hM hε)] with m hm
  rw [dist_zero_right, Real.norm_eq_abs] at hm
  change dist (∫ z, Q m z ∂μ) 0 < ε
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left ((hCompare m).trans_lt ((le_abs_self _).trans_lt hm)) hM.le

/-- Decay against the mixed incoming phase persists for bounded moving tests
whose varying factor depends only on spectators and the outgoing shell. -/
theorem clusterMixedIntegral_tendsto (p : Packets x) (Y : ℕ → Fin (2+a) → Four) (i j : Fin (2+a))
    (hY : Tendsto (fun m => minkowski (Y m i - Y m j) (Y m i - Y m j)) atTop atTop)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E → X → ℂ) (hI : ∀ u, Integrable (T u) μ[p])
    (ha : ∀ u v, T (u + v) =ᵐ[μ[p]] T u + T v)
    (hs : ∀ u v, T (u - v) =ᵐ[μ[p]] T u - T v)
    {K : ℝ} (hT : ∀ u, (∫ z, ‖T u z‖ ∂μ[p]) ≤ K * ‖u‖)
    (F : X → ℂ) (G : E → Shell n → Shell (2+b) → ℂ)
    (hform : ∀ u z, T u z = G u z.1 z.2.2 * F z)
    (v : ℕ → E) {B : ℝ} (hv : ∀ m, ‖v m‖ ≤ B) :
    Tendsto (fun m => ∫ z, T (v m) z * clusterPhase c (Y m) z.2.1 ∂μ[p]) atTop (𝓝 0) :=
  clusterMixedIntegral_phase p (fun m z => clusterPhase c (Y m) z.2.1)
    (fun m => (clusterPhase_measurable c (Y m)).comp measurable_snd.fst)
    (fun m z => clusterPhase_norm c (Y m) z.2.1)
    (clusterReplace_tendsto p Y i j hY) T hI ha hs hT F G hform v hv

end QG.Scalar.Scattering
