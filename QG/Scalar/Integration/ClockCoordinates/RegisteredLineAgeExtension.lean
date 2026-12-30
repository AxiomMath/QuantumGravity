import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Extension of the original and added line reads from joined pairs. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The age identity extends through the dense span of joined pairs, with
pointwise continuity of the read at each age. -/
theorem lineAge_extension (Z : RegisteredClockBlocks) (j : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (C : (Z.H j).E →L[ℂ] Lp E 2 (volume : Measure ℝ))
    (Y : (Z.H j).E →L[ℂ] Lp completedHilbert.E 2 (volume : Measure ℝ))
    (L : ℝ → completedHilbert.E →L[ℂ] E)
    (hp : ∀ u a, ∀ᵐ t : ℝ ∂volume,
      C ((Z.join j).pair u a) t = L t (Y ((Z.join j).pair u a) (clockSpeed Z.s j * t)))
    (v : (Z.H j).E) :
    ∀ᵐ t : ℝ ∂volume, C v t = L t (Y v (clockSpeed Z.s j * t)) := by
  let τ (t : ℝ) := clockSpeed Z.s j * t
  have hSpeed : clockSpeed Z.s j ≠ 0 := by
    unfold clockSpeed gain r
    positivity
  have hτ : Measure.QuasiMeasurePreserving τ volume volume :=
    Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hSpeed
  have hSpan (w : (Z.H j).E) (hw : w ∈ Submodule.span ℂ
      {z | ∃ u a, z = (Z.join j).pair u a}) :
      ∀ᵐ t : ℝ ∂volume, C w t = L t (Y w (τ t)) := by
    induction hw using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨u, a, rfl⟩ := hw
      exact hp u a
    | zero =>
      rw [map_zero, map_zero]
      filter_upwards [Lp.coeFn_zero E 2 (volume : Measure ℝ),
        hτ.ae (Lp.coeFn_zero completedHilbert.E 2 (volume : Measure ℝ))] with t hC hY
      simp only [hC, hY, Pi.zero_apply, map_zero]
    | add u w _ _ hu hw =>
      rw [map_add, map_add]
      filter_upwards [hu, hw, Lp.coeFn_add (C u) (C w), hτ.ae (Lp.coeFn_add (Y u) (Y w))]
        with t hu hw hC hY
      simp only [hC, hY, Pi.add_apply, map_add, hu, hw]
    | smul a w _ hw =>
      rw [map_smul, map_smul]
      filter_upwards [hw, Lp.coeFn_smul a (C w), hτ.ae (Lp.coeFn_smul a (Y w))]
        with t hw hC hY
      simp only [hC, hY, Pi.smul_apply, map_smul, hw]
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp ((Z.join j).full v)
  have hC := (C.continuous.tendsto v).comp hlim
  obtain ⟨m, hm, hLeft⟩ := (tendstoInMeasure_of_tendsto_Lp hC).exists_seq_tendsto_ae
  have hY := (Y.continuous.tendsto v).comp (hlim.comp hm.tendsto_atTop)
  obtain ⟨n, hn, hRight⟩ := (tendstoInMeasure_of_tendsto_Lp hY).exists_seq_tendsto_ae
  filter_upwards [hLeft, hτ.ae hRight, ae_all_iff.mpr (fun k => hSpan (w k) (hw k))]
    with t hLeft hRight he
  have hRight' := ((L t).continuous.tendsto (Y v (τ t))).comp hRight
  exact tendsto_nhds_unique
    ((hLeft.comp hn.tendsto_atTop).congr fun k => he (m (n k))) hRight'

end QG.Scalar.Integration.RegisteredClockBlocks
