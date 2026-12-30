import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMotion
import QG.Scalar.Dynamics.Einstein.MarkedWords.StoneLine

/-! In a moving Weyl or Wick factor a cubic remainder in the label
has zero first and second variation. At this step the estimate is
pointwise in the length, on just the first energy graph. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale} {k : ℕ → ℝ}

private theorem flat_strong {U : ℝ → Unitary H H} (hZero : ∀ v, U 0 v = v)
    (h : ∀ {v w}, Graph (E.power 1) v w →
      ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖U t v - v‖ ≤ C * |t|^3) :
    ResponseStrong (fun t => unitaryOp (U t)) := by
  intro F v hF
  change Tendsto (fun t => U t (F t)) _ (𝓝 (U 0 v))
  rw [hZero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨w,hw,hDist⟩ := Metric.mem_closure_iff.mp
    ((powerSelfAdjoint E 1).dense_domain v) _ hq
  obtain ⟨C,hC⟩ := h (show Graph (E.power 1) w _ from ⟨hw,rfl⟩)
  have hSmall : ∀ᶠ t in 𝓝 (0 : ℝ), C * |t|^3 < ε/4 :=
    (show Continuous (fun t : ℝ => C * |t|^3) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa only [abs_zero,zero_pow (by decide : 3 ≠ 0),mul_zero] using hq))
  filter_upwards [Metric.tendsto_nhds.mp hF _ hq, (hC.and hSmall).filter_mono
    nhdsWithin_le_nhds] with t ht hb
  have h₁ : dist (U t (F t)) (U t w) ≤ dist (F t) v + dist v w := by
    rw [(U t).isometry.dist_eq]
    exact dist_triangle _ _ _
  have h₂ : dist (U t w) w < ε/4 := by
    rw [dist_eq_norm]
    exact hb.1.trans_lt hb.2
  apply (dist_triangle4 (U t (F t)) (U t w) w v).trans_lt
  rw [dist_comm w v]
  linarith only [h₁,h₂,hDist,ht]

theorem scale_flat {U : ℕ → ℝ → Unitary H H} (hk : ∀ᶠ n in atTop, 0 ≤ k n)
    (h : ∀ᶠ n in atTop, (∀ v, U n 0 v = v) ∧ ∀ {v w}, Graph (E.power 1) v w →
      ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖U n t v - v‖ ≤ C * |t|^3) :
    let A := fun n t => unitaryOp (U n t)
    ScaleJet E s k 1 1 A A := by
  intro A
  apply ScaleJet.of_column hk (h.mono fun _ hn => flat_strong hn.1 hn.2)
  intro p u hu
  have hp : ∀ᶠ n in atTop, 0 ≤ (k*p) n :=
    (hk.and hu.1).mono fun _ hn => mul_nonneg hn.1 hn.2
  obtain ⟨_,_,hv⟩ := hu.2 1 1 one_pos
  refine ⟨0,0,hu.congr (h.mono fun n hn => (hn.1 (u n)).symm),ScaleColumn.zero E s hp,
    ScaleColumn.zero E s ((hk.and hp).mono fun _ hn => mul_nonneg hn.1 hn.2),?_⟩
  filter_upwards [h,hv] with n hn hw
  obtain ⟨w,hw,_⟩ := hw 1 le_rfl
  rw [Nat.cast_one] at hw
  obtain ⟨C,hC⟩ := hn.2 hw
  change ResponseExpansion (fun t => U n t (u n)) 0 0
  simp only [ResponseExpansion,hn.1,smul_zero,sub_zero]
  have hT : Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using
      ((show Continuous (fun t : ℝ => C * |t|) by fun_prop).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  apply squeeze_zero_norm' _ hT
  filter_upwards [self_mem_nhdsWithin,hC.filter_mono nhdsWithin_le_nhds] with t ht hb
  have ht₀ : t ≠ 0 := ht
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_pow]
  calc
    _ ≤ (|t|^2)⁻¹ * (C * |t|^3) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * |t| := by
      have ht' := abs_ne_zero.mpr ht₀
      field_simp

end QG.Scalar.Fields
