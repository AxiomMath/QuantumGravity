import QG.Recognition.Stone
import QG.Recognition.Total
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Recover a Stone graph from weak derivatives against invariant total tests. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition

theorem faceStone_graph_of_invariant_tests {H : Hilbert} {ι : Type*}
    (A : Spectrum H) {U : ℝ → Unitary H H} (hA : Stone A U)
    (hGroup : ∀ t r x, U t (U r x) = U (t + r) x)
    (hContinuous : ∀ x, Continuous (fun t => U t x))
    (e : ι → H.E) (he : Total e)
    (hInvariant : ∀ t i, ∃ (c : ℂ), ∃ j, U t (e i) = c • e j)
    {x y : H.E}
    (hWeak : ∀ i, HasDerivAt (fun t => ⟪e i, U t x⟫_ℂ) ⟪e i, Complex.I • y⟫_ℂ 0) :
    Graph A.operator x y := by
  have hZero (v : H.E) : U 0 v = v := by
    rw [hA.1]
    change A.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  have hShift (t : ℝ) (v w : H.E) : ⟪w, U t v⟫_ℂ = ⟪U (-t) w,v⟫_ℂ := by
    rw [← (U t).inner_map_map (U (-t) w) v, hGroup, add_neg_cancel, hZero]
  let v (t : ℝ) := U t (Complex.I • y)
  have hv : Continuous v := hContinuous _
  have hAt (i : ι) (t : ℝ) : HasDerivAt (fun r => ⟪e i,U r x⟫_ℂ) ⟪e i,v t⟫_ℂ t := by
    obtain ⟨c,j,hj⟩ := hInvariant (-t) i
    have h0 : HasDerivAt (fun r => ⟪e j,U r x⟫_ℂ) ⟪e j,Complex.I • y⟫_ℂ (t - t) := by
      rw [sub_self]
      exact hWeak j
    have h := (h0.comp_sub_const t t).const_mul (conj c)
    have hp (r : ℝ) : ⟪e i,U r x⟫_ℂ = conj c * ⟪e j,U (r - t) x⟫_ℂ := by
      calc
        _ = ⟪e i,U t (U (r - t) x)⟫_ℂ := by rw [hGroup, show t + (r - t) = r by ring]
        _ = _ := by rw [hShift t, hj, inner_smul_left]
    simp only [hp, v, hShift t (Complex.I • y) (e i), hj, inner_smul_left]
    exact h
  have hOrbit (t : ℝ) : U t x = x + ∫ r in (0 : ℝ)..t, v r := by
    apply eqByTotal he
    intro i
    have hc : Continuous (fun r => ⟪e i,v r⟫_ℂ) := continuous_const.inner hv
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hAt i r)
      (hc.intervalIntegrable 0 t)
    change (∫ r in (0 : ℝ)..t, innerSL ℂ (e i) (v r)) = _ at hh
    rw [(innerSL ℂ (e i)).intervalIntegral_comp_comm (hv.intervalIntegrable 0 t), hZero] at hh
    change ⟪e i, (∫ r in (0 : ℝ)..t, v r)⟫_ℂ = ⟪e i,U t x⟫_ℂ - ⟪e i,x⟫_ℂ at hh
    rw [inner_add_right, hh]
    abel
  apply (hA.2 x y).mp
  simp_rw [hOrbit]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 0)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add x
  simpa only [v, hZero] using hd

end QG.Scalar.Laboratory
