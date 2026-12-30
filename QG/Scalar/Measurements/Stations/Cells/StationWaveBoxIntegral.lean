import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Recovering the spacetime (L^1) estimate from smooth tests on the open rectangle. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem smoothOpenApprox {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    ∃ χ : ℕ → ℝ × ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n)) ∧ (∀ n p, χ n p ∈ Icc 0 1) ∧
      (∀ n, tsupport (χ n) ⊆ U) ∧
      (∀ p ∈ U, ∀ᶠ n in atTop, χ n p = 1) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  have hCutoff (n : ℕ) :
      ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ p, χ p ∈ Icc 0 1) ∧
        tsupport χ ⊆ U ∧ ∀ p ∈ Subtype.val '' K n, χ p = 1 := by
    let S : Set (ℝ × ℝ) := Subtype.val '' K n
    have hS : IsCompact S := (K.isCompact n).image continuous_subtype_val
    have hSU : S ⊆ U := by
      rintro p ⟨q, _, rfl⟩
      exact q.property
    obtain ⟨L, hL, hSL, hLU⟩ := exists_compact_between hS hU hSU
    obtain ⟨χ, hχ, hRange, hSupport, hOne⟩ := exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) isOpen_interior hS.isClosed hSL
    refine ⟨χ, hχ, fun p => hRange (mem_range_self p), ?_, fun p hp => (hOne p).mp hp⟩
    rw [tsupport, hSupport]
    exact (closure_minimal interior_subset hL.isClosed).trans hLU
  choose χ hχ hRange hSupport hOne using hCutoff
  refine ⟨χ, hχ, hRange, hSupport, ?_⟩
  intro p hp
  obtain ⟨m, hm⟩ := K.exists_mem ⟨p, hp⟩
  exact (eventually_ge_atTop m).mono fun n hn =>
    hOne n p ⟨⟨p, hp⟩, K.subset hn hm, rfl⟩

theorem stationWaveBoxIntegral {l d M : ℝ} (hl : 0 < l) (hd : 0 < d)
    {W : ℝ × ℝ → ℝ} (hc : ContinuousOn W (Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d))
    (test : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Ioo (0:ℝ) l ×ˢ Ioo (0:ℝ) d → (∀ p, |f p| ≤ 1) →
      (∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, W (t,r) * f (t,r)) ≤ M) :
    (∫ r in (0:ℝ)..d, ∫ t in (0:ℝ)..l, |W (t,r)|) ≤ M := by
  let U := Ioo (0:ℝ) l ×ˢ Ioo (0:ℝ) d
  let C := Icc (0:ℝ) l ×ˢ Icc (0:ℝ) d
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUC : U ⊆ C := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  let P := U ∩ W ⁻¹' Ioi (0:ℝ)
  let N := U ∩ W ⁻¹' Iio (0:ℝ)
  have hP : IsOpen P := (hc.mono hUC).isOpen_inter_preimage hU isOpen_Ioi
  have hN : IsOpen N := (hc.mono hUC).isOpen_inter_preimage hU isOpen_Iio
  obtain ⟨χ, hχ, hχRange, hχSupport, hχOne⟩ := smoothOpenApprox hP
  obtain ⟨ψ, hψ, hψRange, hψSupport, hψOne⟩ := smoothOpenApprox hN
  let f (n : ℕ) (p : ℝ × ℝ) := χ n p - ψ n p
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := (hχ n).sub (hψ n)
  have hfSupport (n : ℕ) : tsupport (f n) ⊆ U := by
    have hSub : Function.support (f n) ⊆ tsupport (χ n) ∪ tsupport (ψ n) := by
      intro p hp
      by_contra h
      have hχ₀ : χ n p = 0 := image_eq_zero_of_notMem_tsupport fun hpχ => h (Or.inl hpχ)
      have hψ₀ : ψ n p = 0 := image_eq_zero_of_notMem_tsupport fun hpψ => h (Or.inr hpψ)
      exact hp (by simp [f, hχ₀, hψ₀])
    exact (closure_minimal hSub ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
      (union_subset ((hχSupport n).trans inter_subset_left) ((hψSupport n).trans inter_subset_left))
  have hfBound (n : ℕ) (p : ℝ × ℝ) : |f n p| ≤ 1 := by
    obtain ⟨hχ₀, hχ₁⟩ := hχRange n p
    obtain ⟨hψ₀, hψ₁⟩ := hψRange n p
    exact abs_le.mpr ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hF (n : ℕ) : ContinuousOn (fun p => W p * f n p) C :=
    hc.mul (hf n).continuous.continuousOn
  have hAbs : ContinuousOn (fun p => |W p|) C := by
    simpa only [Real.norm_eq_abs] using hc.norm
  have hFubini {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G C) :
      (∫ p in U, G p) = ∫ t in (0:ℝ)..l, ∫ r in (0:ℝ)..d, G (t,r) := by
    have hInt : IntegrableOn G U := (hG.integrableOn_compact hC).mono_set hUC
    rw [Measure.volume_eq_prod ℝ ℝ] at hInt ⊢
    simp_rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hd.le,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_prod G hInt
  have hLimit : Tendsto (fun n => ∫ p in U, W p * f n p) atTop
      (𝓝 (∫ p in U, |W p|)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |W p|)
      (fun n => ((hF n).integrableOn_compact hC |>.mono_set hUC).aestronglyMeasurable)
      ((hAbs.integrableOn_compact hC).mono_set hUC) ?_ ?_
    · intro n
      exact ae_of_all _ fun p => by
        simp only [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hfBound n p)
    · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      apply tendsto_const_nhds.congr'
      rcases lt_trichotomy (W p) 0 with hn | hz | hpos
      · filter_upwards [hψOne p ⟨hp, hn⟩] with n hψp
        have hχp : χ n p = 0 := image_eq_zero_of_notMem_tsupport
          fun h => hn.not_gt ((hχSupport n h).2)
        simp [f, hχp, hψp, abs_of_neg hn]
      · exact Eventually.of_forall fun n => by simp [hz]
      · filter_upwards [hχOne p ⟨hp, hpos⟩] with n hχp
        have hψp : ψ n p = 0 := image_eq_zero_of_notMem_tsupport
          fun h => hpos.not_gt ((hψSupport n h).2)
        simp [f, hχp, hψp, abs_of_pos hpos]
  have hEstimate : (∫ p in U, |W p|) ≤ M :=
    le_of_tendsto' hLimit fun n => by
      rw [hFubini (hF n)]
      exact test (f n) (hf n) (hfSupport n) (hfBound n)
  have hSwap : IntegrableOn (Function.uncurry (fun t r => |W (t,r)|))
      (uIoc 0 l ×ˢ uIoc 0 d) := by
    rw [uIoc_of_le hl.le, uIoc_of_le hd.le]
    exact (hAbs.integrableOn_compact hC).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← intervalIntegral_intervalIntegral_swap hSwap, ← hFubini hAbs]
  exact hEstimate

end QG.Scalar.Measurements.Stations
