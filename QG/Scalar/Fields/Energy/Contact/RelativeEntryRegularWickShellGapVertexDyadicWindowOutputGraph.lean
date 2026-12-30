import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility
import QG.Scalar.Scattering.Delay.DelayGraphLimits

/-! Common output free-energy graph bounds for finite window sums. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous
open private power_graph_of_projection bandSymbol_bound from QG.Scalar.Scattering.Delay.DelayGraphLimits

private theorem wickVertexDyadic_nonnegativeWindow {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (b : ℝ) :
    E.P (Iic b) = E.P (Icc 0 b) := by
  have h : ind (Ici (0 : ℝ)) + ind (Iio 0) = (1 : ℝ → ℂ) := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [ind, hx, not_lt.mpr, lt_of_not_ge]
  have hP : E.P (Ici 0) = 1 := by
    ext v
    have hs : E.P (Ici 0) v + E.P (Iio 0) v = v := by
      rw [← boundedInd E measurableSet_Ici, ← boundedInd E measurableSet_Iio,
        ← boundedAdd E (indBB measurableSet_Ici) (indBB measurableSet_Iio), h, boundedOne]
    rwa [hE, zero_apply, add_zero] at hs
  rw [← Ici_inter_Iic, E.inter _ _ measurableSet_Ici measurableSet_Iic, hP, one_mul]

/-- On the common output window, the shifted power graph has a single
bounded representative. It carries the operator sum through any chosen
nonnegative output energy weight. -/
theorem wickVertexDyadic_windowOutputGraph {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p)
    {T : ℕ → Op H} {U : Op H} (hSum : HasSum T U)
    (hT : ∀ n, (E.P (Iic b)).comp (T n) = T n) :
    ∃ B : Op H, ‖B‖ ≤ (1+b)^p ∧ ‖B.comp U‖ ≤ (1+b)^p * ‖U‖ ∧
      ∀ v, Graph (E.power p) (U v) (B (U v)) ∧
        (∀ n, Graph (E.power p) (T n v) (B (T n v))) ∧
        HasSum (fun n => B (T n v)) (B (U v)) := by
  have hClip : (E.P (Iic b)).comp U = U := by
    let A := ContinuousLinearMap.compL ℂ H.E H.E H.E (E.P (Iic b))
    exact (hSum.mapL A).unique (hSum.congr_fun (fun n => hT n))
  obtain ⟨B, hB, hGraph⟩ := power_graph_of_projection E (measurableSet_Icc (a := 0) (b := b))
    (p := p) (C := (1+b)^p) (Real.rpow_nonneg (by positivity) p) (fun e he => by
      simpa only [max_eq_left hp] using bandSymbol_bound (p := p) he)
  refine ⟨B, hB, (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _)), fun v => ?_⟩
  have hV := hGraph (U v)
  rw [← wickVertexDyadic_nonnegativeWindow E hE b] at hV
  have hFix : E.P (Iic b) (U v) = U v := DFunLike.congr_fun hClip v
  rw [hFix] at hV
  refine ⟨hV, fun n => ?_, ?_⟩
  · have hn := hGraph (T n v)
    rw [← wickVertexDyadic_nonnegativeWindow E hE b] at hn
    have hnFix : E.P (Iic b) (T n v) = T n v := DFunLike.congr_fun (hT n) v
    rwa [hnFix] at hn
  · exact (hSum.mapL (B.comp ((ContinuousLinearMap.apply ℂ H.E) v)))

end QG.Scalar.Fields
