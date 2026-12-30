import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHardy
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Smooth interior approximation of radial derivatives with both endpoint constraints. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open QG.ScalarModel.Null QG.Scalar.Laboratory
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Interval

set_option autoImplicit false

variable {B ε : ℝ} {h : ℝ → ℝ}

private theorem smooth_square_approx (hm : Measurable h)
    (hi : IntegrableOn (fun t => (h t)^2) (Ioo 0 B)) (hε : 0 < ε) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∫ t in Ioo 0 B, (h t - p t)^2) < ε := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 B)
  have hL : MemLp h 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hs := Real.sqrt_pos.mpr hε
  obtain ⟨p, _, hp, he⟩ := hL.exist_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top
    (by norm_num) (half_pos hs)
  refine ⟨p, hp, (Real.sqrt_lt_sqrt_iff_of_pos hε).mp ?_⟩
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [toReal_eLpNorm, ENNReal.toReal_ofReal (half_pos hs).le,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hm.sub hp.continuous.measurable).aestronglyMeasurable] at hu
  simp only [Pi.sub_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hu
  rw [Real.sqrt_eq_rpow, one_div]
  exact hu.trans_lt (half_lt_self hs)

private theorem interior_square_approx (hm : Measurable h)
    (hi : IntegrableOn (fun t => (h t)^2) (Ioo 0 B)) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 B ∧
      (∫ t in Ioo 0 B, (h t - g t)^2) < ε := by
  obtain ⟨p, hp, he⟩ := smooth_square_approx hm hi hε
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hex (n : ℕ) := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_Ioo : IsOpen (Ioo (r n/2) (B-r n/2)))
    (isClosed_Icc : IsClosed (Icc (r n) (B-r n)))
    (fun _ ht => ⟨by linarith [ht.1, hr n], by linarith [ht.2, hr n]⟩)
  choose χ hχ hχr hχs hχ1 using hex
  have hsm (n : ℕ) : ContDiff ℝ ∞ (χ n) := by simpa using hχ n
  let F := fun (n : ℕ) (t : ℝ) => (h t - χ n t * p t)^2
  have hpi : IntegrableOn (fun t => (p t)^2) (Ioo 0 B) :=
    (hp.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht : Tendsto (fun n => ∫ t in Ioo 0 B, F n t) atTop
      (𝓝 (∫ t in Ioo 0 B, (h t - p t)^2)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => 2*(h t)^2 + 2*(p t)^2)
      (fun n => ((hm.sub ((hsm n).continuous.measurable.mul hp.continuous.measurable)).pow_const
        2).aestronglyMeasurable) ((hi.const_mul 2).add (hpi.const_mul 2)) ?_ ?_
    · intro n
      filter_upwards with t
      obtain ⟨ha,hb⟩ := hχr n (mem_range_self t)
      have hsq : (χ n t * p t)^2 ≤ (p t)^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (h t + χ n t * p t)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim.eventually_lt_const ht.1,
        hlim.eventually_lt_const (sub_pos.mpr ht.2)] with n h₁ h₂
      simp [F, (hχ1 n t).mp ⟨h₁.le, by linarith⟩]
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const he).exists
  refine ⟨fun t => χ n t * p t, (hsm n).mul hp, tsupport_mul_subset_left.trans ?_, hn⟩
  have hs : tsupport (χ n) ⊆ Icc (r n/2) (B-r n/2) :=
    closure_minimal (by rw [hχs]; exact Ioo_subset_Icc_self) isClosed_Icc
  exact hs.trans (fun _ ht => ⟨by linarith [ht.1, hr n], by linarith [ht.2, hr n]⟩)

private theorem integral_radial_sq_le (hb : 0 < B) (hh : MemLp h 2 (volume.restrict (Ioo 0 B))) :
    (∫ t in Ioo 0 B, h t)^2 ≤ B * ∫ t in Ioo 0 B, (h t)^2 := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 B)
  let a := ∫ t, h t ∂μ
  have hs : Integrable (fun t => (h t)^2) μ :=
    (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have hl : Integrable (fun t => 2 * (a/B) * h t) μ := (hh.integrable (by norm_num)).const_mul _
  have hm : μ.real univ = B := by simp [μ, Measure.real, Real.volume_Ioo, hb.le]
  have hc : Integrable (fun _ : ℝ => (a/B)^2) μ := integrable_const _
  have hv : 0 ≤ ∫ t, (h t)^2 - 2*(a/B)*h t + (a/B)^2 ∂μ :=
    integral_nonneg fun t => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (h t - a/B)]
  rw [integral_add (show Integrable (fun t => (h t)^2 - 2*(a/B)*h t) μ from hs.sub hl) hc, integral_sub hs hl, integral_const_mul, integral_const, hm,
    smul_eq_mul] at hv
  change 0 ≤ (∫ t, (h t)^2 ∂μ) - 2*(a/B)*a + B*(a/B)^2 at hv
  change a^2 ≤ B*(∫ t, (h t)^2 ∂μ)
  field_simp at hv
  linarith
/-- The derivative approximation has zero mean exactly. Its primitive
therefore vanishes near the vertex and near the rim. -/
theorem faceRadial_zeroMean_approx (hb : 0 < B) (hm : Measurable h)
    (hi : IntegrableOn (fun t => (h t)^2) (Ioo 0 B))
    (hz : (∫ t in Ioo 0 B, h t) = 0) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 B ∧
      (∫ t in Ioo 0 B, g t) = 0 ∧ (∫ t in Ioo 0 B, (h t - g t)^2) < ε := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 B)
  let b : ContDiffBump (B/2) := ⟨B/8, B/4, by positivity, by linarith⟩
  let φ := b.normed volume
  have hφ : ContDiff ℝ ∞ φ := b.contDiff_normed
  have hsφ : tsupport φ ⊆ Ioo 0 B := by
    rw [show tsupport φ = _ from b.tsupport_normed_eq, Real.closedBall_eq_Icc]
    change Icc (B/2-B/4) (B/2+B/4) ⊆ Ioo 0 B
    exact fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφ1 : (∫ t, φ t ∂μ) = 1 := by
    rw [show (∫ t, φ t ∂μ) = ∫ t, φ t from setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ ht => image_eq_zero_of_notMem_tsupport (fun hm => ht (hsφ hm)))]
    exact b.integral_normed
  have hφL : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport b.hasCompactSupport_normed
  have hφ2 : Integrable (fun t => (φ t)^2) μ :=
    (memLp_two_iff_integrable_sq hφL.aestronglyMeasurable).mp hφL
  let A := ∫ t, (φ t)^2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hpA : 0 < 2*(1+B*A) := by positivity
  obtain ⟨p, hp, hsp, he⟩ := interior_square_approx hm hi (div_pos hε hpA)
  have hpL : MemLp p 2 μ := hp.continuous.memLp_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure (hsp.trans Ioo_subset_Icc_self))
  have hhL : MemLp h 2 μ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  let m := ∫ t, p t ∂μ
  let g := fun t => p t - m * φ t
  have hg : ContDiff ℝ ∞ g := hp.sub (contDiff_const.mul hφ)
  have hsg : tsupport g ⊆ Ioo 0 B :=
    (tsupport_sub p (fun t => m * φ t)).trans
      (union_subset hsp (tsupport_mul_subset_right.trans hsφ))
  refine ⟨g, hg, hsg, ?_, ?_⟩
  · change (∫ t, p t - m * φ t ∂μ) = 0
    rw [integral_sub (hpL.integrable (by norm_num)) ((hφL.integrable (by norm_num)).const_mul m),
      integral_const_mul, hφ1, mul_one]
    exact sub_self m
  let u := fun t => h t - p t
  have hu : MemLp u 2 μ := hhL.sub hpL
  have hu2 := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  have hm2 : m^2 ≤ B * ∫ t, (u t)^2 ∂μ := by
    have hmu : (∫ t, u t ∂μ) = -m := by
      rw [show (∫ t, u t ∂μ) = (∫ t, h t ∂μ) - ∫ t, p t ∂μ from
        integral_sub (hhL.integrable (by norm_num)) (hpL.integrable (by norm_num)),
        show (∫ t, h t ∂μ) = 0 from hz, zero_sub]
    simpa only [show (∫ t in Ioo 0 B, u t) = -m from hmu, neg_sq] using
      integral_radial_sq_le hb hu
  have hgL : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure (hsg.trans Ioo_subset_Icc_self))
  have hd : Integrable (fun t => (h t - g t)^2) μ :=
    (memLp_two_iff_integrable_sq (hhL.sub hgL).aestronglyMeasurable).mp (hhL.sub hgL)
  calc
    _ ≤ ∫ t, 2*(u t)^2 + 2*m^2*(φ t)^2 ∂μ := by
      refine integral_mono hd ((hu2.const_mul 2).add (hφ2.const_mul (2*m^2))) fun t => ?_
      dsimp [g, u]
      nlinarith [sq_nonneg (h t - p t - m*φ t)]
    _ = 2 * (∫ t, (u t)^2 ∂μ) + 2*m^2*A := by
      rw [integral_add (hu2.const_mul 2) (hφ2.const_mul (2*m^2)),
        integral_const_mul, integral_const_mul]
    _ ≤ (∫ t, (u t)^2 ∂μ) * (2*(1+B*A)) := by nlinarith [mul_le_mul_of_nonneg_right hm2 hA]
    _ < ε := (lt_div_iff₀ hpA).mp he

end QG.Scalar.Measurements.Stations
