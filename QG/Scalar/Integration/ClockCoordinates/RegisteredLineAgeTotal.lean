import QG.ScalarModel.BlackHoles.Clock
import QG.Boson.Completion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Totality of the clock line paired with a uniformly bounded spatial read. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

/-- An age field in the common pointwise range is determined by its tests
against the spatial reads weighted by the rescaled clock line. -/
theorem lineAge_total {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (L : Line) (speed : ℝ) (hSpeed : 0 < speed) (W : Submodule ℂ E)
    (y : completedHilbert.E → ℝ → E)
    (hAge : ∀ u, Continuous (y u))
    (hInput : ∀ t, Continuous (fun u => y u t))
    (hBound : ∀ u t, ‖y u t‖ ≤ ‖y u 0‖)
    (hRange : ∀ t, Set.range (fun u => y u t) = (W : Set E))
    (v : Lp E 2 (volume : Measure ℝ)) (hv : ∀ᵐ t ∂volume, v t ∈ W)
    (hTest : ∀ u a, (∫ t : ℝ, ⟪L.Y a (speed * t) • y u t, v t⟫_ℂ) = 0) :
    v = 0 := by
  have hInner (u : completedHilbert.E) : ∀ᵐ t ∂volume, ⟪y u t, v t⟫_ℂ = 0 := by
    let g (t : ℝ) : ℂ := ⟪y u t, v t⟫_ℂ
    have hg : MemLp g 2 volume := by
      apply ((Lp.memLp v).norm.const_mul ‖y u 0‖).mono'
        ((hAge u).aestronglyMeasurable.inner (Lp.aestronglyMeasurable v))
      exact ae_of_all _ fun t =>
        (norm_inner_le_norm (y u t) (v t)).trans
          (mul_le_mul_of_nonneg_right (hBound u t) (norm_nonneg _))
    let f (t : ℝ) := g (speed⁻¹ * t)
    have hf : MemLp f 2 volume := by
      have hMeas : Measurable (fun t : ℝ => speed⁻¹ * t) := measurable_const.mul measurable_id
      refine MemLp.comp_of_map (g := g) ?_ hMeas.aemeasurable
      rw [Real.map_volume_mul_left (inv_ne_zero hSpeed.ne')]
      exact hg.smul_measure ENNReal.ofReal_ne_top
    obtain ⟨a, ha⟩ := L.complete f hf
    have hOrth : (∫ t, conj (L.Y a t) * f t) = 0 := by
      let F (t : ℝ) := ⟪L.Y a (speed * t) • y u t, v t⟫_ℂ
      calc
        (∫ t, conj (L.Y a t) * f t) = ∫ t, F (speed⁻¹ * t) := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only [F, inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hSpeed.ne', one_mul, f, g]
        _ = 0 := by rw [Measure.integral_comp_inv_mul_left, show (∫ t, F t) = 0 from hTest u a,
          smul_zero]
    let q := hf.toLp f
    have hq : q = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [L2.inner_def, ← hOrth]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, ha] with t hqf hYa
      rw [RCLike.inner_apply', hYa, hqf]
    have hfZero : ∀ᵐ t ∂volume, f t = 0 := by
      have hcoe : q =ᵐ[volume] f := hf.coeFn_toLp
      rw [hq] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_zero ℂ 2 volume)
    have hBack := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hSpeed.ne').ae hfZero
    filter_upwards [hBack] with t ht
    simpa only [f, g, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSpeed.ne', one_mul] using ht
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun n => hInner (denseSeq completedHilbert.E n)),
    hv, Lp.coeFn_zero E 2 volume] with t ht htW hZero
  have hAll : (fun u => ⟪y u t, v t⟫_ℂ) = fun _ => 0 :=
    (denseRange_denseSeq completedHilbert.E).equalizer
      ((hInput t).inner continuous_const) continuous_const (funext ht)
  obtain ⟨u, hu⟩ : v t ∈ Set.range (fun u => y u t) := (hRange t).symm ▸ htW
  rw [hZero]
  exact inner_self_eq_zero.mp (by simpa only [hu] using congrFun hAll u)

end QG.Scalar.Integration.RegisteredClockBlocks
