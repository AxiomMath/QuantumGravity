import QG.Scalar.Scattering.AnnularFrames.CellAnnularSection
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The annular L² section is differentiable with a bound independent of the annulus radii. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem chi_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |deriv chi t| ≤ B := by
  have hc : IsCompact (tsupport chi) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (chi_support.trans Set.Ioo_subset_Icc_self)
  have hcont := (chi_smooth 1).continuous_deriv_one
  obtain ⟨B, hB⟩ := hc.bddAbove_image hcont.abs.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport chi
  · exact (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  · simp [deriv_of_notMem_tsupport ht]

private def waveLp (W : AnnularProfile) (i : ℕ) : Lp ℝ 2 velocityMeasure :=
  (W.regular i).toLp (W.wave i)

private theorem waveLp_norm (W : AnnularProfile) (i : ℕ) : ‖waveLp W i‖ = 1 := by
  have h : ‖waveLp W i‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← W.unit i]
    apply integral_congr_ae
    filter_upwards [(W.regular i).coeFn_toLp] with u hu
    change waveLp W i u = W.wave i u at hu
    change ⟪waveLp W i u, waveLp W i u⟫_ℝ = _
    rw [hu, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (waveLp W i)]

private theorem sectionLp_finset (W : AnnularProfile) (a : ℕ → ℝ)
    (ha : Summable fun i => ‖a i‖^2) (s : Finset ℕ) (hs : ∀ i ∉ s, a i = 0) :
    sectionLp W a ha = ∑ i ∈ s, a i • waveLp W i := by
  apply Lp.ext
  let b (i : ℕ) := a i • waveLp W i
  have hb (i : ℕ) : (b i : Space3 → ℝ) =ᵐ[velocityMeasure] fun u => a i * W.wave i u := by
    filter_upwards [Lp.coeFn_smul (a i) (waveLp W i), (W.regular i).coeFn_toLp] with u hu hw
    change waveLp W i u = W.wave i u at hw
    change b i u = _ at hu
    rw [hu, Pi.smul_apply, hw, smul_eq_mul]
  change sectionLp W a ha =ᵐ[velocityMeasure] (∑ i ∈ s, b i : Lp ℝ 2 velocityMeasure)
  filter_upwards [sectionLp_ae W a ha, Lp.coeFn_fun_finsetSum s b, ae_all_iff.mpr hb] with u hu hsum hbi
  rw [hu, hsum, sectionValue, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun i _ => by simp [hbi i, smul_eq_mul, mul_comm]
  · intro i hi
    simp [hs i hi]

private def aDeriv (first : ℕ) (E : ℝ) (i : ℕ) : ℝ :=
  if first ≤ i then deriv chi (E / (2 : ℝ)^i) / (2 : ℝ)^i else 0

private theorem aDeriv_formula (first : ℕ) (E : ℝ) (i : ℕ) :
    HasDerivAt (fun e => if first ≤ i then chi (e / (2 : ℝ)^i) else 0)
      (aDeriv first E i) E := by
  by_cases hi : first ≤ i
  · simp only [aDeriv, ite_eq_left hi]
    have h := ((chi_smooth 1).differentiable (by decide) (E / (2 : ℝ)^i)).hasDerivAt.comp E
      ((hasDerivAt_id E).div_const ((2 : ℝ)^i))
    change HasDerivAt (chi ∘ fun e : ℝ => e / (2 : ℝ)^i)
      (deriv chi (E / (2 : ℝ)^i) / (2 : ℝ)^i) E
    rw [div_eq_mul_inv (deriv chi _)]
    simpa only [one_div, id_eq] using h
  · simp only [aDeriv, ite_eq_right hi]
    exact hasDerivAt_const E 0

private theorem deriv_mem_shell {first i : ℕ} {E : ℝ} (hi : aDeriv first E i ≠ 0) :
    E / (2 : ℝ)^i ∈ Set.Ioo (1 / 2 : ℝ) 2 := by
  by_cases h : first ≤ i
  · apply chi_support
    apply support_deriv_subset
    exact fun hz => hi (by simp [aDeriv, h, hz])
  · exact (hi (by simp [aDeriv, h])).elim

private theorem aDeriv_le {first i : ℕ} {E B : ℝ} (hE : 0 < E) (hB : 0 ≤ B)
    (hχ : ∀ t, |deriv chi t| ≤ B) :
    |aDeriv first E i| ≤ 2 * B / E := by
  by_cases hz : aDeriv first E i = 0
  · rw [hz, abs_zero]
    positivity
  have hu := (deriv_mem_shell hz).2
  have hpow : (2 : ℝ)^i > 0 := by positivity
  have he : E < 2 * (2 : ℝ)^i := (div_lt_iff₀ hpow).mp hu
  have hi : first ≤ i := by
    by_contra hn
    exact hz (by simp [aDeriv, hn])
  rw [aDeriv, ite_eq_left hi, abs_div, abs_of_pos hpow]
  apply (div_le_div_iff₀ hpow hE).mpr
  exact (mul_le_mul_of_nonneg_right (hχ _) hE.le).trans (by nlinarith [mul_le_mul_of_nonneg_left he.le hB])

private theorem aDeriv_two {first : ℕ} {E : ℝ}
    (hne : ∃ i, aDeriv first E i ≠ 0) : ∃ n, ∀ i, aDeriv first E i ≠ 0 → i ∈ ({n, n+1} : Finset ℕ) := by
  let n := Nat.find hne
  refine ⟨n, fun i hi => ?_⟩
  have hni : n ≤ i := Nat.find_min' hne hi
  have hmin : aDeriv first E n ≠ 0 := Nat.find_spec hne
  have hp (j : ℕ) : 0 < (2 : ℝ)^j := by positivity
  have hupper := (div_lt_iff₀ (hp n)).mp (deriv_mem_shell hmin).2
  have hlower := (lt_div_iff₀ (hp i)).mp (deriv_mem_shell hi).1
  have hsmall : i < n + 2 := by
    by_contra! hh
    have hpow : (2 : ℝ)^(n+2) ≤ (2 : ℝ)^i := pow_le_pow_right₀ (by norm_num) hh
    rw [pow_add] at hpow
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at hpow
    linarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem energySection_measurable (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) :
    Measurable (fun z : ℝ × Space3 => (profile first hfirst ε hε).atEnergy z.1 z.2) := by
  let W := profile first hfirst ε hε
  let term (i : ℕ) (z : ℝ × Space3) := W.wave i z.2 * coefficient W z.1 i
  have ht (i : ℕ) : Measurable (term i) := by
    have hw : Measurable (fun z : ℝ × Space3 => W.wave i z.2) :=
      ((profile_wave_smooth first hfirst ε hε i 0).continuous.comp continuous_snd).measurable
    by_cases hi : first ≤ i
    · have hh : Measurable (fun z : ℝ × Space3 => chi (z.1 / (2 : ℝ)^i)) :=
        ((chi_smooth 0).continuous.comp (continuous_fst.div_const ((2 : ℝ)^i))).measurable
      simp only [term, W, coefficient, profile, ite_eq_left hi]
      exact hw.mul hh
    · simp [term, W, coefficient, profile, hi]
  apply measurable_of_tendsto_metrizable
    (f := fun N z => ∑ i ∈ Finset.range N, term i z)
  · intro N
    exact (Finset.range N).measurable_fun_sum (fun i _ => ht i)
  · apply tendsto_pi_nhds.mpr
    intro z
    rw [atEnergy_eq_sectionValue]
    simpa only [term, smul_eq_mul] using
      (sectionValue_hasSum W (coefficient W z.1) z.2).tendsto_sum_nat

/-- The constant is chosen once from the dyadic cutoff. It works for every
first layer and every positive family of annulus ceilings. -/
theorem energySection_deriv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
      (hε : ∀ i, 0 < ε i) (E : ℝ), 0 < E →
      ∃ d : Lp ℝ 2 velocityMeasure,
        HasDerivAt (energySection first hfirst ε hε) d E ∧ ‖d‖ ≤ C / E := by
  obtain ⟨B, hB, hχ⟩ := chi_deriv_bound
  refine ⟨4 * B, by positivity, fun first hfirst ε hε E hE => ?_⟩
  let W := profile first hfirst ε hε
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * (E + 1)) (show (1 : ℝ) < 2 by norm_num)
  let s := Finset.range N
  let d := ∑ i ∈ s, aDeriv first E i • waveLp W i
  refine ⟨d, ?_, ?_⟩
  · have hD : HasDerivAt (fun e => ∑ i ∈ s, coefficient W e i • waveLp W i) d E :=
      HasDerivAt.fun_sum fun i _ => (aDeriv_formula first E i).smul_const (waveLp W i)
    apply hD.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show E < E + 1 by linarith)] with e he
    apply sectionLp_finset
    intro i hi
    have hi' : N ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    have hp : (2 : ℝ)^N ≤ (2 : ℝ)^i := pow_le_pow_right₀ (by norm_num) hi'
    have hlow : e / (2 : ℝ)^i ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hzero : chi (e / (2 : ℝ)^i) = 0 := by
      by_contra hn
      have h := chi_support (subset_closure (show e / (2 : ℝ)^i ∈ Function.support chi from hn))
      exact not_lt_of_ge hlow h.1
    simp [coefficient, profile, hzero]
  · have hterm (i : ℕ) : ‖aDeriv first E i • waveLp W i‖ ≤ 2 * B / E := by
      rw [norm_smul, waveLp_norm, mul_one, Real.norm_eq_abs]
      exact aDeriv_le hE hB hχ
    by_cases hne : ∃ i, aDeriv first E i ≠ 0
    · obtain ⟨n, hn⟩ := aDeriv_two hne
      let t : Finset ℕ := {n, n+1}
      calc
        ‖d‖ ≤ ∑ i ∈ s, ‖aDeriv first E i • waveLp W i‖ := norm_sum_le _ _
        _ = ∑ i ∈ s ∩ t, ‖aDeriv first E i • waveLp W i‖ := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro i hi hnot
          have hz : aDeriv first E i = 0 := by
            by_contra hz
            exact hnot (Finset.mem_inter.mpr ⟨hi, hn i hz⟩)
          simp [hz]
        _ ≤ ∑ i ∈ t, ‖aDeriv first E i • waveLp W i‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun i _ _ => norm_nonneg _)
        _ ≤ ∑ i ∈ t, 2 * B / E := Finset.sum_le_sum fun i _ => hterm i
        _ = 4 * B / E := by
          simp [t]
          ring
    · push Not at hne
      simp [d, hne, div_nonneg (by positivity : 0 ≤ 4 * B) hE.le]

end QG.Scalar.Scattering.AnnularFrame
