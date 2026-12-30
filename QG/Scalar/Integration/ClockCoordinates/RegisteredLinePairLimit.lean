import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Extension of guarded coefficient identities from joined pairs. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000

/-- A guarded coefficient identity on joined pairs extends to the entire joined
block by (L^2) convergence and a quasi-measure-preserving pullback. -/
theorem linePair_limit (Z : RegisteredClockBlocks) (j : ℕ)
    {α : Type} [MeasurableSpace α] {ν : Measure α}
    (L R : (Z.H j).E →L[ℂ] Lp completedHilbert.E 2 ν)
    (τ : α → α) (hτ : Measure.QuasiMeasurePreserving τ ν ν)
    (A B : α → Op completedHilbert) (G : α → Prop)
    (hPair : ∀ u a, ∀ᵐ p ∂ν, G p →
      A p (L ((Z.join j).pair u a) p) = B p (R ((Z.join j).pair u a) (τ p)))
    (v : (Z.H j).E) : ∀ᵐ p ∂ν, G p → A p (L v p) = B p (R v (τ p)) := by
  have hSpan (w : (Z.H j).E) (hw : w ∈ Submodule.span ℂ
      {z | ∃ u a, z = (Z.join j).pair u a}) :
      ∀ᵐ p ∂ν, G p → A p (L w p) = B p (R w (τ p)) := by
    induction hw using Submodule.span_induction with
    | mem _ hw =>
      obtain ⟨u, a, rfl⟩ := hw
      exact hPair u a
    | zero =>
      rw [map_zero, map_zero]
      have hZero := Lp.coeFn_zero completedHilbert.E 2 ν
      filter_upwards [hZero, hτ.ae hZero] with p hl hr _
      simp only [hl, hr, Pi.zero_apply, map_zero]
    | add u w _ _ hu hw =>
      rw [map_add, map_add]
      filter_upwards [hu, hw, Lp.coeFn_add (L u) (L w), hτ.ae (Lp.coeFn_add (R u) (R w))]
        with p hu hw hl hr hp
      simp only [hl, hr, Pi.add_apply, map_add, hu hp, hw hp]
    | smul a w _ hw =>
      rw [map_smul, map_smul]
      filter_upwards [hw, Lp.coeFn_smul a (L w), hτ.ae (Lp.coeFn_smul a (R w))]
        with p hw hl hr hp
      simp only [hl, hr, Pi.smul_apply, map_smul, hw hp]
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp ((Z.join j).full v)
  have hl := (L.continuous.tendsto v).comp hlim
  obtain ⟨m, hm, hleft⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have hr := (R.continuous.tendsto v).comp (hlim.comp hm.tendsto_atTop)
  obtain ⟨n, hn, hright⟩ := (tendstoInMeasure_of_tendsto_Lp hr).exists_seq_tendsto_ae
  filter_upwards [hleft, hτ.ae hright, ae_all_iff.mpr (fun k => hSpan (w k) (hw k))]
    with p hleft hright he hp
  have hA := ((A p).continuous.tendsto (L v p)).comp (hleft.comp hn.tendsto_atTop)
  have hB := ((B p).continuous.tendsto (R v (τ p))).comp hright
  exact tendsto_nhds_unique (hA.congr fun k => he (m (n k)) hp) hB

end QG.Scalar.Integration.RegisteredClockBlocks
