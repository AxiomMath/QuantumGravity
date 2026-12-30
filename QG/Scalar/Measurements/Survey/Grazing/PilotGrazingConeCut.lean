import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A compact smooth extension of the principal symbol in translated Cartesian coordinates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

set_option autoImplicit false

private abbrev Phase := Space3 × Space3

/-- Localize the symbol near the compact set and bound all translated phase derivatives. -/
theorem pilotGrazingConeCut {K U : Set PilotRayState} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : PilotRayState → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ V : Set PilotRayState, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
    ∃ r > (0:ℝ), ∃ F : PilotRayState → Phase → ℂ, ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
    (∀ a ∈ V, ∀ w ∈ ball (0:Phase) r, F a w = (f (a.1,a.2.1,a.2.2+w) : ℂ)) ∧
    (∀ a, ContDiff ℝ ∞ (F a)) ∧
    (∀ n, Continuous (fun a => iteratedFDeriv ℝ n (F a) 0)) ∧
    (∀ a n w, ‖iteratedFDeriv ℝ n (F a) w‖ ≤ T n) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, _, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening isClosed_cthickening
      (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hSupp : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hSupport]
    exact closure_thickening_subset_cthickening _ _
  let G (a : PilotRayState) : ℂ := ((χ a * f a : ℝ) : ℂ)
  have hOutside (a : PilotRayState) (ha : a ∉ cthickening δ K) : G a = 0 := by
    change ((χ a * f a : ℝ) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => ha (hSupp h)), zero_mul, Complex.ofReal_zero]
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_iff_contDiffAt.mpr
    intro a
    by_cases ha : a ∈ U
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp a
        (hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds ha)))
    · have hNear := isClosed_cthickening.isOpen_compl.mem_nhds (show a ∉ cthickening δ K from
        fun h => ha (hδU h))
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hNear] with b hb
      exact hOutside b hb
  have hGcompact : HasCompactSupport G := HasCompactSupport.intro hK.cthickening hOutside
  have hDcont (n : ℕ) : Continuous (iteratedFDeriv ℝ n G) :=
    hG.continuous_iteratedFDeriv (m := n) (by simp)
  have hBounds (n : ℕ) : ∃ M ≥ (0 : ℝ), ∀ a, ‖iteratedFDeriv ℝ n G a‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hGcompact.iteratedFDeriv n).exists_bound_of_continuous (hDcont n)
    exact ⟨max M 0, le_max_right _ _, fun a => (hM a).trans (le_max_left _ _)⟩
  choose T hT hBound using hBounds
  let L : Phase →L[ℝ] PilotRayState :=
    (ContinuousLinearMap.inr ℝ Param (ℝ × Phase)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)
  have hNorm (w : Phase) : ‖L w‖ = ‖w‖ := by
    change ‖((0 : Param),(0 : ℝ),w)‖ = ‖w‖
    simp [Prod.norm_def, norm_nonneg]
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound L zero_le_one (fun w => by rw [hNorm, one_mul])
  have hShift (a : PilotRayState) (w : Phase) : a + L w = (a.1,a.2.1,a.2.2+w) := by
    rcases a with ⟨θ,t,q⟩
    change (θ,t,q) + ((0 : Param),(0 : ℝ),w) = _
    simp only [Prod.mk_add_mk, add_zero]
  let F (a : PilotRayState) (w : Phase) : ℂ := G (a + L w)
  have hTranslated (a : PilotRayState) : ContDiff ℝ ∞ (fun u : PilotRayState => G (a + u)) :=
    hG.comp (contDiff_const.add contDiff_id)
  have hDeriv (a : PilotRayState) (n : ℕ) (w : Phase) :
      iteratedFDeriv ℝ n (F a) w =
        (iteratedFDeriv ℝ n G (a + L w)).compContinuousLinearMap (fun _ : Fin n => L) := by
    change iteratedFDeriv ℝ n ((fun u => G (a + u)) ∘ L) w = _
    rw [L.iteratedFDeriv_comp_right (hTranslated a) w (by simp), iteratedFDeriv_comp_add_left]
  let r := δ/4
  have hr : 0 < r := by dsimp only [r]; positivity
  let V := thickening r K
  have hVU : V ⊆ U := (thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by dsimp only [r]; linarith only [hδ]) K).trans hδU)
  refine ⟨V, isOpen_thickening, self_subset_thickening hr K, hVU, r, hr, F, T, hT, ?_, ?_, ?_, ?_⟩
  · intro a ha w hw
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.mp ha
    have hDist : dist (a + L w) a < r := by
      rw [dist_eq_norm, add_sub_cancel_left, hNorm]
      simpa only [mem_ball, dist_zero_right] using hw
    have hClose : a + L w ∈ cthickening (δ/2) K := by
      apply thickening_subset_cthickening
      apply mem_thickening_iff.mpr
      refine ⟨b, hb, (dist_triangle _ a _).trans_lt ?_⟩
      dsimp only [r] at hDist hab
      linarith only [hDist, hab]
    change ((χ (a + L w) * f (a + L w) : ℝ) : ℂ) = _
    rw [(hOne _).mp hClose, one_mul, hShift]
  · intro a
    exact (hTranslated a).comp L.contDiff
  · intro n
    have hZero : (fun a => iteratedFDeriv ℝ n (F a) 0) =
        fun a => (iteratedFDeriv ℝ n G a).compContinuousLinearMap (fun _ : Fin n => L) := by
      funext a
      rw [hDeriv, L.map_zero, add_zero]
    rw [hZero]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin n => L)).continuous.comp
      (hDcont n)
  · intro a n w
    rw [hDeriv]
    have hProduct : ∏ _ : Fin n, ‖L‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hProduct).trans (hBound n _))

end QG.Scalar.Measurements.Stations
