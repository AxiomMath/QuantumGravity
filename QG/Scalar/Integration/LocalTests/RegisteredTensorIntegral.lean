import QG.Boson.Removal.Modes
import QG.Scalar.Scattering.UpperClock.Operators.CellReferenceProjection

/-! Momentum charts and squared norms for the tensor conversion law. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal
open Scattering.ReferencePair (pairChart chart_preserving chart_symm)

set_option autoImplicit false

/-- Total momentum on an ordered pair preserves null sets from the one-leg shell. -/
theorem total_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun k : Shell 2 => fun _ : Fin 1 => k 0 + k 1)
      volume volume := by
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he := (volume_preserving_funUnique (Fin 1) Space3).symm e
  have h := he.quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_fst.comp
    (chart_preserving.symm pairChart).quasiMeasurePreserving)
  have hfun : e.symm ∘ Prod.fst ∘ pairChart.symm = (fun k : Shell 2 => fun _ : Fin 1 => k 0 + k 1) := by
    funext k i
    simp only [Function.comp_apply, chart_symm]
    rfl
  rwa [hfun] at h

private theorem norm_sq_lp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (ae_of_all _ fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm)

private theorem integrable_spin_sum {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {F : X × I → ℝ} (hF : AEStronglyMeasurable F (μ.prod Measure.count))
    (hpos : ∀ z, 0 ≤ F z) :
    Integrable F (μ.prod Measure.count) ↔ Integrable (fun x => ∑ i, F (x, i)) μ := by
  have hrows : ∀ x, Integrable (fun i => F (x, i)) Measure.count :=
    fun _ => integrable_count_iff.2 (hasSum_fintype _).summable
  rw [integrable_prod_iff hF]
  simp only [Real.norm_of_nonneg (hpos _), integral_count]
  exact ⟨And.right, fun h => ⟨ae_of_all _ hrows, h⟩⟩

private theorem integral_spin_sum {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {F : X × I → ℝ} (hF : Integrable F (μ.prod Measure.count)) :
    (∫ z, F z ∂μ.prod Measure.count) = ∫ x, ∑ i, F (x, i) ∂μ := by
  rw [integral_prod _ hF]
  simp only [integral_count]

/-- The one-leg squared norm in momentum and spin coordinates. -/
theorem one_mode_integral_sq (u : Lp ℂ 2 (dm 1)) :
    Integrable (fun p : Space3 => ∑ d : Component, ‖u ((fun _ => p), fun _ => d)‖ ^ 2)
      volume ∧
    (∫ p : Space3, ∑ d : Component, ‖u ((fun _ => p), fun _ => d)‖ ^ 2) = ‖u‖ ^ 2 := by
  let E (q : Shell 1) := ∑ s : Spins 1, ‖u (q, s)‖ ^ 2
  have hU : Integrable (fun z : Modes 1 => ‖u z‖ ^ 2)
      ((volume : Measure (Shell 1)).prod Measure.count) :=
    (Lp.memLp u).integrable_norm_pow (by decide)
  have hE : Integrable E volume :=
    (integrable_spin_sum hU.aestronglyMeasurable (fun _ => sq_nonneg _)).mp hU
  let e := MeasurableEquiv.funUnique (Fin 1) Space3
  have he := (volume_preserving_funUnique (Fin 1) Space3).symm e
  have hsum (p : Space3) : E (e.symm p) =
      ∑ d : Component, ‖u ((fun _ => p), fun _ => d)‖ ^ 2 :=
    (Equiv.sum_comp (Equiv.funUnique (Fin 1) Component).symm
      (fun s : Spins 1 => ‖u (e.symm p, s)‖ ^ 2)).symm
  have hcomp := (he.integrable_comp_emb e.symm.measurableEmbedding).mpr hE
  refine ⟨hcomp.congr (ae_of_all _ hsum), ?_⟩
  calc
    _ = ∫ p, E (e.symm p) := integral_congr_ae (ae_of_all _ fun p => (hsum p).symm)
    _ = ∫ q, E q := he.integral_comp' E
    _ = ∫ z : Modes 1, ‖u z‖ ^ 2 ∂dm 1 := (integral_spin_sum hU).symm
    _ = ‖u‖ ^ 2 := (norm_sq_lp u).symm

/-- The two-leg squared norm in total momentum, first momentum and spin coordinates. -/
theorem two_modes_memLp (f : Space3 → Space3 → Spins 2 → ℂ)
    (hg : AEStronglyMeasurable (fun z : Modes 2 => f (z.1 0 + z.1 1) (z.1 0) z.2) (dm 2))
    (hf : ∀ p, Integrable (fun k => ∑ s, ‖f p k s‖ ^ 2) volume)
    (hi : Integrable (fun p => ∫ k, ∑ s, ‖f p k s‖ ^ 2) volume) :
    let g := fun z : Modes 2 => f (z.1 0 + z.1 1) (z.1 0) z.2
    ∃ h : MemLp g 2 (dm 2), ‖h.toLp g‖ ^ 2 = ∫ p, ∫ k, ∑ s, ‖f p k s‖ ^ 2 := by
  intro g
  let V := (volume : Measure Space3).prod (volume : Measure Space3)
  let S := (Measure.count : Measure (Spins 2))
  let e : (Space3 × Space3) × Spins 2 ≃ᵐ Modes 2 :=
    pairChart.prodCongr (MeasurableEquiv.refl (Spins 2))
  have he : MeasurePreserving e (V.prod S) (dm 2) :=
    chart_preserving.prod (MeasurePreserving.id S)
  let F (z : (Space3 × Space3) × Spins 2) := ‖f z.1.1 z.1.2 z.2‖ ^ 2
  have hF (z : (Space3 × Space3) × Spins 2) : ‖g (e z)‖ ^ 2 = F z := by
    have hz : (pairChart z.1 0 + pairChart z.1 1, pairChart z.1 0) = z.1 :=
      (chart_symm (pairChart z.1)).symm.trans (pairChart.symm_apply_apply z.1)
    change ‖f (pairChart z.1 0 + pairChart z.1 1) (pairChart z.1 0) z.2‖ ^ 2 = _
    exact congrArg (fun q : Space3 × Space3 => ‖f q.1 q.2 z.2‖ ^ 2) hz
  have hmeas : AEStronglyMeasurable F (V.prod S) :=
    ((hg.norm.pow 2).comp_quasiMeasurePreserving he.quasiMeasurePreserving).congr
      (ae_of_all _ hF)
  let G (z : Space3 × Space3) := ∑ s, F (z, s)
  have hG : AEStronglyMeasurable G V :=
    Finset.aestronglyMeasurable_fun_sum _ fun s _ =>
      Measure.ae_count_iff.mp hmeas.prodMk_right s
  have hGi : Integrable G V := by
    refine (integrable_prod_iff hG).2 ⟨ae_of_all _ hf, ?_⟩
    simpa only [G, F, Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] using hi
  have hFi : Integrable F (V.prod S) :=
    (integrable_spin_sum hmeas (fun _ => sq_nonneg _)).mpr hGi
  have hgi : Integrable (fun z : Modes 2 => ‖g z‖ ^ 2) (dm 2) :=
    (he.integrable_comp_emb e.measurableEmbedding).mp
      (hFi.congr (ae_of_all _ fun z => (hF z).symm))
  have h : MemLp g 2 (dm 2) := (memLp_two_iff_integrable_sq_norm hg).mpr hgi
  refine ⟨h, ?_⟩
  rw [norm_sq_lp]
  calc
    _ = ∫ z : Modes 2, ‖g z‖ ^ 2 ∂dm 2 := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with z hz
      rw [hz]
    _ = ∫ z, ‖g (e z)‖ ^ 2 ∂V.prod S :=
      (he.integral_comp' (fun z : Modes 2 => ‖g z‖ ^ 2)).symm
    _ = ∫ z, F z ∂V.prod S := integral_congr_ae (ae_of_all _ hF)
    _ = ∫ z, G z ∂V := integral_spin_sum hFi
    _ = _ := integral_prod _ hGi

end QG.Scalar.Integration.RegisteredTensor
