import QG.Scalar.Geometry.Normalization.VacuumSourceBox
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The product box transfer in the original spatial Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- Every zero with a positive fourth derivative in some direction has
an open neighborhood on which compact tests see zero signed source in
the limit. The test and integral are in the original spatial coordinates. -/
theorem exists_open_vacuum_source_cancellation_of_positive_fourth {h : Function3}
    (hh : ContDiff ℝ 4 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z v : Space3} (hv₄ : 0 < iteratedFDeriv ℝ 4 h z (fun _ => v))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) (i : Axis) :
    ∃ U : Set Space3, IsOpen U ∧ z ∈ U ∧ ∀ {φ : Function3},
      Continuous φ → tsupport φ ⊆ U →
      let u (n : ℕ) : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
      Tendsto (fun n => ∫ x, (partialD (u n) i x * grad2 (u n) x) * φ x) atTop (𝓝 0) := by
  have hv : v ≠ 0 := by
    intro hzero
    subst v
    rw [ContinuousMultilinearMap.map_coord_zero _ (i := 0) rfl] at hv₄
    exact lt_irrefl _ hv₄
  let P : Submodule ℝ Space3 := ℝ ∙ v
  let E := Pᗮ
  let eV := LinearEquiv.toSpanNonzeroSingleton ℝ Space3 v hv
  let e : (E × ℝ) ≃ₗ[ℝ] Space3 :=
    (LinearEquiv.refl ℝ E).prodCongr eV |>.trans (E.prodEquivOfIsCompl P P.isCompl_orthogonal.symm)
  let Φ : (E × ℝ) ≃ₜ Space3 :=
    e.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addLeft z)
  have hΦ (p : E × ℝ) : Φ p = (z + (p.1 : Space3)) + p.2 • v := by
    change z + e p = _
    rw [LinearEquiv.trans_apply, Submodule.coe_prodEquivOfIsCompl']
    change z + ((p.1 : Space3) + p.2 • v) = _
    rw [add_assoc]
  have hΦ0 : Φ ((0 : E), (0 : ℝ)) = z := by simp [hΦ]
  let c := iteratedFDeriv ℝ 4 h z (fun _ => v) / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have h4C : Continuous (fun p => iteratedFDeriv ℝ 4 h p (fun _ => v)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => Space3) ℝ (fun _ => v)).continuous.comp
      (hh.continuous_iteratedFDeriv (m := 4) (by decide))
  have h4Ev : ∀ᶠ x in 𝓝 z, c ≤ iteratedFDeriv ℝ 4 h x (fun _ => v) := by
    exact (h4C.continuousAt.eventually (Ioi_mem_nhds (by dsimp only [c]; linarith))).mono fun _ h => h.le
  obtain ⟨M₀, hME⟩ := vacuum_root_gradient_eventually_bounded hh hn he z
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left ..
  have hCombo := h4Ev.and (hME.mono fun _ hG j => (hG j).trans (le_max_right 0 M₀))
  obtain ⟨η, hη, hloc⟩ := Metric.eventually_nhds_iff_ball.1 hCombo
  let δ := η / (2 * (1 + ‖v‖))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hClose (y : E) (hy : y ∈ closedBall (0 : E) δ)
      (t : ℝ) (ht : t ∈ Icc (-δ) δ) : z + (y : Space3) + t • v ∈ ball z η := by
    rw [mem_closedBall, dist_zero_right] at hy
    have hys : ‖(y : Space3)‖ ≤ δ := hy
    have ht' : ‖t‖ ≤ δ := abs_le.mpr ht
    rw [mem_ball, dist_eq_norm, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    have hEst := add_le_add hys (mul_le_mul_of_nonneg_right ht' (norm_nonneg v))
    refine hEst.trans_lt ?_
    dsimp only [δ]
    have hp : 0 < 1 + ‖v‖ := by positivity
    apply (lt_of_sub_pos)
    field_simp [hp.ne']
    nlinarith only [hη, mul_pos hη hp]
  let U := Φ '' (ball (0 : E) δ ×ˢ Ioo (-δ) δ)
  refine ⟨U, Φ.isOpenMap _ (isOpen_ball.prod isOpen_Ioo), ?_, ?_⟩
  · exact ⟨(0, 0), ⟨mem_ball_self hδ, ⟨neg_lt_zero.mpr hδ, hδ⟩⟩, hΦ0⟩
  intro φ hφ hφU
  let ψ := φ ∘ Φ
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have : IsAddHaarMeasure μ := isAddHaarMeasure_basis_addHaar _
  have hψ : Continuous ψ := hφ.comp Φ.continuous
  have hTs : tsupport ψ = Φ ⁻¹' tsupport φ := by
    unfold tsupport
    rw [show Function.support ψ = Φ ⁻¹' Function.support φ from rfl, Φ.preimage_closure]
  have hψK : tsupport ψ ⊆ closedBall (0 : E) δ ×ˢ Icc (-δ) δ := by
    intro p hp
    rw [hTs] at hp
    obtain ⟨q, hq, heq⟩ := hφU hp
    have hpq : q = p := Φ.injective heq
    subst q
    exact ⟨ball_subset_closedBall hq.1, Ioo_subset_Icc_self hq.2⟩
  have hBox := tendsto_regularized_vacuum_source_prod_box (μ := μ) hh hn he
    (z := fun y : E => z + (y : Space3)) (continuous_const.add continuous_subtype_val)
    v i (isCompact_closedBall 0 δ) hc
    (fun y hy t ht => (hloc _ (hClose y hy t ht)).1) hM
    (fun y hy t ht => (hloc _ (hClose y hy t ht)).2) hψ hψK hr hrp
  let ν := μ.prod (volume : Measure ℝ)
  have hback : Measure.map Φ.symm volume = Measure.map e.symm volume := by
    change Measure.map (e.symm.toContinuousLinearEquiv ∘ (fun x => -z + x)) volume = _
    have hm : Measurable (fun x : Space3 => -z + x) := measurable_const.add measurable_id
    rw [← Measure.map_map e.symm.toContinuousLinearEquiv.continuous.measurable hm, map_add_left_eq_self]
    rfl
  have : IsAddHaarMeasure (Measure.map e.symm (volume : Measure Space3)) := by infer_instance
  have hmeas := isAddLeftInvariant_eq_smul (Measure.map e.symm (volume : Measure Space3)) ν
  let k := addHaarScalarFactor (Measure.map e.symm (volume : Measure Space3)) ν
  have htrans : Measure.map Φ.symm volume = k • ν := hback.trans hmeas
  dsimp only
  have hBox' := hBox.const_mul (k : ℝ)
  rw [mul_zero] at hBox'
  refine hBox'.congr fun n => ?_
  let u : Function3 := fun x => (h x + (r n)^4) ^ ((4 : ℝ)⁻¹)
  let S : Function3 := fun x => (partialD u i x * grad2 u x) * φ x
  have hChange := integral_map_equiv (μ := volume) Φ.symm.toMeasurableEquiv (S ∘ Φ)
  change (∫ y, (S ∘ Φ) y ∂Measure.map Φ.symm volume) = ∫ x, (S ∘ Φ) (Φ.symm x) at hChange
  rw [htrans, integral_smul_nnreal_measure] at hChange
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at hChange
  change (k : ℝ) * (∫ p, S (Φ p) ∂ν) = ∫ x, S x at hChange
  simpa only [S, u, ψ, ν, Function.comp_apply, hΦ] using hChange

end QG.Scalar.Geometry
