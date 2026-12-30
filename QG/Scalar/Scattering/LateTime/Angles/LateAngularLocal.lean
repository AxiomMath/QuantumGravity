import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Point-centered angular secants and their integrated estimates. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

theorem late_angular_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ} {K : ℝ} {W : Set X} (hW : Convex ℝ W)
    (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, ‖f x - f y‖ ≤ K*‖x-y‖) :
    ∀ x ∈ W, ∀ y ∈ W, ‖f x - f y‖ ≤ K*‖x-y‖ := by
  intro x hx y hy
  have hf (z : X) (hz : z ∈ W) : ContinuousAt f z := by
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    have hcont : Continuous (fun u : X => K*‖u-z‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    have hbound : Tendsto (fun u : X => K*‖u-z‖) (𝓝 z) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using (hcont.continuousAt (x := z)).tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((h z hz).mono fun u hu => by simpa only [norm_sub_rev] using hu) hbound
  let γ : ℝ → X := AffineMap.lineMap x y
  let A := K*‖x-y‖
  let S : Set ℝ := {t | ‖f x - f (γ t)‖ ≤ A*t}
  have hγ : Continuous γ := (lipschitzWith_lineMap x y).continuous
  have hγW (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ W := hW.lineMap_mem hx hy ht
  have hnorm : ContinuousOn (fun t => ‖f x - f (γ t)‖) (Icc (0:ℝ) 1) := by
    intro t ht
    exact ((continuousAt_const.sub ((hf (γ t) (hγW t ht)).comp hγ.continuousAt)).norm).continuousWithinAt
  have hclosed : IsClosed (S ∩ Icc (0:ℝ) 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hnorm (continuous_const.mul continuous_id).continuousOn
  have hstart : (0:ℝ) ∈ S := by
    change ‖f x-f (AffineMap.lineMap x y (0:ℝ))‖ ≤ A*0
    simp
  have hwalk : Icc (0:ℝ) 1 ⊆ S := hclosed.Icc_subset_of_forall_mem_nhdsWithin hstart (by
    rintro t ⟨ht,htI⟩
    have hlocal : ∀ᶠ u in 𝓝[>] t, ‖f (γ t)-f (γ u)‖ ≤ K*‖γ t-γ u‖ :=
      (hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (h (γ t) (hγW t (Ico_subset_Icc_self htI)))
    change ∀ᶠ u in 𝓝[>] t, u ∈ S
    filter_upwards [hlocal, (show Ioi t ∈ 𝓝[>] t from self_mem_nhdsWithin)] with u hu htu
    have hdist : ‖γ t-γ u‖ = (u-t)*‖x-y‖ := by
      rw [← dist_eq_norm]
      change dist (AffineMap.lineMap x y t) (AffineMap.lineMap x y u) = _
      rw [dist_lineMap_lineMap,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr htu.le),
        dist_eq_norm]
    change ‖f x-f (γ u)‖ ≤ A*u
    calc
      _ ≤ ‖f x-f (γ t)‖ + ‖f (γ t)-f (γ u)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A*t + K*((u-t)*‖x-y‖) := add_le_add ht (hu.trans_eq (by rw [hdist]))
      _ = _ := by dsimp only [A]; ring)
  have hend : (1:ℝ) ∈ S := hwalk (right_mem_Icc.mpr zero_le_one)
  change ‖f x-f (AffineMap.lineMap x y (1:ℝ))‖ ≤ (K*‖x-y‖)*1 at hend
  simpa only [AffineMap.lineMap_apply_one,mul_one] using hend

theorem late_angular_local_integral {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace Ω] {ν : Measure Ω} {W : Set X} {x : X} {F : X → Ω → ℂ}
    {D L : ℝ} {g : Ω → ℝ} (hW : W ∈ 𝓝 x) (hg : Integrable g ν)
    (hF : ∀ y, AEStronglyMeasurable (F y) ν)
    (h : ∀ᵐ u ∂ν, ∀ y ∈ W, ‖F y u‖ ≤ D*g u ∧
      ∀ᶠ z in 𝓝 y, ‖F y u - F z u‖ ≤ L*g u*‖y-z‖) :
    ‖∫ u, F x u ∂ν‖ ≤ D*(∫ u, g u ∂ν) ∧
      ∀ᶠ y in 𝓝 x, ‖(∫ u, F x u ∂ν) - (∫ u, F y u ∂ν)‖ ≤ L*(∫ u, g u ∂ν)*‖x-y‖ := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hW
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hdom (y : X) (hy : y ∈ W) : ∀ᵐ u ∂ν, ‖F y u‖ ≤ D*g u :=
    h.mono fun u hu => (hu y hy).1
  have hint (y : X) (hy : y ∈ W) : Integrable (F y) ν :=
    (hg.const_mul D).mono' (hF y) (hdom y hy)
  refine ⟨(norm_integral_le_of_norm_le (hg.const_mul D) (hdom x (hball hx))).trans_eq
    (integral_const_mul D g),?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hdiff : ∀ᵐ u ∂ν, ‖F x u - F y u‖ ≤ (L*g u)*‖x-y‖ := by
    filter_upwards [h] with u hu
    exact late_angular_local (f := fun z => F z u) (K := L*g u) (convex_ball x r)
      (fun z hz => (hu z (hball hz)).2) x hx y hy
  rw [← integral_sub (hint x (hball hx)) (hint y (hball hy))]
  exact (norm_integral_le_of_norm_le ((hg.const_mul L).mul_const ‖x-y‖) hdiff).trans_eq
    (by rw [integral_mul_const,integral_const_mul])

end QG.Scalar.Scattering
