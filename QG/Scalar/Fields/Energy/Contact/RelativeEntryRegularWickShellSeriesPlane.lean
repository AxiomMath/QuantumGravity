import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute coefficient sums on the original contact plane. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

/-- The plane integral retains the spectator and spin coordinates. A
pointwise mode identity on this plane, with an integrable common
wave-product majorant, may be integrated term by term. -/
theorem relativeEntry_wickShellSeries_planeHasSum {ι : Type*} [Countable ι] {m : ℕ}
    (c : ι → ℂ) (hc : Summable fun i => ‖c i‖)
    (mode : ι → RegularWickShellCoordinates m → ℂ)
    (K : RegularWickShellCoordinates m → ℂ)
    {G : RegularWickShellCoordinates m → ℝ}
    (hG : Integrable G (relativeEntry_wickShellMeasure m))
    (hG₀ : ∀ᵐ p ∂relativeEntry_wickShellMeasure m, 0 ≤ G p)
    (hMeas : ∀ i, AEStronglyMeasurable (mode i) (relativeEntry_wickShellMeasure m))
    (hBound : ∀ i, ∀ᵐ p ∂relativeEntry_wickShellMeasure m, ‖mode i p‖ ≤ G p)
    (hPlane : ∀ᵐ p ∂relativeEntry_wickShellMeasure m, HasSum (fun i => c i * mode i p) (K p)) :
    HasSum (fun i => ∫ p, c i * mode i p ∂relativeEntry_wickShellMeasure m)
      (∫ p, K p ∂relativeEntry_wickShellMeasure m) := by
  let μ := relativeEntry_wickShellMeasure m
  let g (i : ι) (p : RegularWickShellCoordinates m) := ‖c i‖ * G p
  refine hasSum_integral_of_dominated_convergence g
    (fun i => (hMeas i).const_mul (c i)) ?_ ?_ ?_ hPlane
  · intro i
    filter_upwards [hBound i] with p hp
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  · exact ae_of_all μ fun p => hc.mul_right (G p)
  · have hg : (fun p => ∑' i, g i p) = fun p => (∑' i, ‖c i‖) * G p := by
      funext p
      exact tsum_mul_right
    rw [hg]
    refine (hG.const_mul _).congr (hG₀.mono fun _ _ => rfl)

/-- The matrix element of a norm-convergent upward operator series is the
integral of the full plane kernel if each mode has the original contact
matrix element and the mode series is absolutely dominated there. -/
theorem relativeEntry_wickShellSeries_planePairing {H : Hilbert} {ι : Type*} {m : ℕ}
    (B : ι → Op H) (c : ι → ℂ) (T : Op H) (hT : HasSum (fun i => c i • B i) T)
    (u v : H.E) (mode : ι → RegularWickShellCoordinates m → ℂ)
    (K : RegularWickShellCoordinates m → ℂ)
    (hMode : ∀ i, ⟪u, B i v⟫_ℂ = ∫ p, mode i p ∂relativeEntry_wickShellMeasure m)
    (hPlane : HasSum (fun i => ∫ p, c i * mode i p ∂relativeEntry_wickShellMeasure m)
      (∫ p, K p ∂relativeEntry_wickShellMeasure m)) :
    ⟪u, T v⟫_ℂ = ∫ p, K p ∂relativeEntry_wickShellMeasure m := by
  let L : Op H →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H.E v)
  have hL : HasSum
      (fun i => ∫ p, c i * mode i p ∂relativeEntry_wickShellMeasure m) (L T) := by
    apply (hT.mapL L).congr_fun
    intro i
    change (∫ p, c i * mode i p ∂relativeEntry_wickShellMeasure m) = ⟪u, (c i • B i) v⟫_ℂ
    rw [smul_apply, inner_smul_right, hMode, integral_const_mul]
  exact hL.unique hPlane

end QG.Scalar.Fields
