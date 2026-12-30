import QG.Scalar.Fields.Operators.StrongUnitaryComparison

/-! Comparison along a reached unitary column on a closed time interval. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

open private tendsto_unitary_symm_apply from QG.Scalar.Fields.Operators.StrongUnitaryComparison

set_option autoImplicit false

theorem flight_compare_run {H : Hilbert} (U V : ℝ → Unitary H H)
    (G F : ℝ → Op H) {a b : ℝ} (hab : a ≤ b)
    (hU : ∀ v, U a v = v) (hV : ∀ v, V a v = v)
    (hu : ∀ v, ContinuousOn (fun s => U s v) (Icc a b))
    (hv : ∀ v, ContinuousOn (fun s => V s v) (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun r => U r v) (G s (U s v)) s)
    (he : ∀ s ∈ Ioo a b, ∀ v, HasDerivAt (fun r => V r v) (F s (V s v)) s)
    {B : ℝ} (v : H.E)
    (h : ∀ s ∈ Ioo a b, ‖G s (V s v) - F s (V s v)‖ ≤ B) :
    ∀ s ∈ Icc a b, ‖U s v - V s v‖ ≤ B * (s-a) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · intro s hs
    have hs' : s = a := le_antisymm hs.2 hs.1
    subst s
    simp [hU, hV]
  let p (s : ℝ) := (U s).symm (V s v)
  let R (s : ℝ) := (U s).symm (F s (V s v) - G s (V s v))
  have hDeriv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt p (R s) s := by
    apply inverse_unitary_column_deriv (fun w => (hd s hs w).continuousAt) _ (he s hs v)
    simpa only [p, LinearIsometryEquiv.apply_symm_apply] using hd s hs (p s)
  have hp : ContinuousOn p (Icc a b) := fun s hs =>
    unitary_tendsto_apply
      (tendsto_unitary_symm_apply (fun w => (hu w s hs).tendsto)) (hv v s hs).tendsto
  have hMean (z : ℝ × ℝ) (hz : z ∈ Ioo a b ×ˢ Ioo a b) :
      ‖p z.2 - p z.1‖ ≤ B * ‖z.2 - z.1‖ :=
    (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hDeriv t ht).hasDerivWithinAt) (fun t ht => by
        dsimp [R]
        rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
        exact h t ht) hz.1 hz.2
  have hLeft : ContinuousOn (fun z : ℝ × ℝ => ‖p z.2 - p z.1‖) (Icc a b ×ˢ Icc a b) :=
    ((hp.comp continuous_snd.continuousOn (fun _ hz => hz.2)).sub
      (hp.comp continuous_fst.continuousOn (fun _ hz => hz.1))).norm
  have hRight : Continuous (fun z : ℝ × ℝ => B * ‖z.2 - z.1‖) :=
    continuous_const.mul ((continuous_snd.sub continuous_fst).norm)
  have hClosure : closure (Ioo a b ×ˢ Ioo a b) = Icc a b ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioo hab'.ne]
  have hStart : p a = v := by
    change (U a).symm (V a v) = v
    rw [(hV v).trans (hU v).symm, LinearIsometryEquiv.symm_apply_apply]
  intro s hs
  have hEnd := le_on_closure hMean (hClosure ▸ hLeft) hRight.continuousOn
    (x := (a,s)) (by rw [hClosure]; exact ⟨⟨le_rfl, hab⟩, hs⟩)
  rw [norm_sub_rev, ← (U s).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply]
  change ‖p s - v‖ ≤ _
  simpa only [hStart, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] using hEnd

end QG.Scalar.Fields
