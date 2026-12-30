import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRelativeBlock
import QG.Spectral.Continuous

/-! The three multiplier bounds in the common-scalar argument can be
checked on the original spectral intervals. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private boundedSmul boundedSub bbSub from QG.Spectral.Continuous

/-- Spectral multiplier comparison on one sharp spectral subspace. -/
theorem wickVertexDyadic_norm_on_event {H : Hilbert} {X : Type} [MeasurableSpace X]
    (E : Spectral H X) {s : Set X} (hs : MeasurableSet s)
    {f : X → ℂ} (hf : IsBoundedBorel f) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ s, ‖f x‖ ≤ L) {v : H.E} (hv : E.P s v = v) :
    ‖E.bounded f v‖ ≤ L * ‖v‖ := by
  have he : E.bounded f v = E.bounded (f * ind s) v := by
    conv_lhs => rw [← hv, ← boundedInd E hs, boundedMul E hf (indBB hs)]
  rw [he]
  apply ContinuousLinearMap.le_of_opNorm_le _ (boundedNorm E (bbMul hf (indBB hs)) hL _) _
  intro x
  by_cases hx : x ∈ s
  · simpa only [Pi.mul_apply, ind, indicator_of_mem hx, Pi.one_apply, mul_one] using h x hx
  · simpa only [Pi.mul_apply, ind, indicator_of_notMem hx, mul_zero, norm_zero] using hL

/-- On two spectral intervals the relative block needs only the pointwise
oscillation and inverse bounds on their respective multiplier symbols. -/
theorem wickVertexDyadic_relativeSpectralBlock {H : Hilbert} {X : Type} [MeasurableSpace X]
    (E : Spectral H X) (U B : Op H) {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {g i : X → ℂ} (hg : IsBoundedBorel g) (hi : IsBoundedBorel i) (hReal : star g = g)
    {δ η a : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (ha : 0 < a)
    (hB : ∀ {f : X → ℂ}, IsBoundedBorel f → ∀ v, B (E.bounded f v) = E.bounded f (B v))
    (hU : ∀ u v : H.E, ‖⟪u,U v⟫_ℂ‖ ≤ δ * (‖B u‖ * ‖B v‖))
    (hDx : ∀ z ∈ s, ‖g z - (a : ℂ)‖ ≤ a * η)
    (hRy : ∀ z ∈ t, ‖(a : ℂ) * i z - 1‖ ≤ η)
    (hR : ∀ z ∈ t, ‖i z‖ ≤ a⁻¹) (x y : H.E)
    (hx : E.P s x = x) (hy : E.P t y = y) :
    ‖⟪x, E.bounded g (U (E.bounded i y)) - U y⟫_ℂ‖ ≤
      2 * δ * η * (‖B x‖ * ‖B y‖) := by
  let D := E.bounded g
  let R := E.bounded i
  have hLeft : E.P s (B x) = B x := by
    rw [← boundedInd E hs, ← hB (indBB hs), boundedInd E hs, hx]
  have hRight : E.P t (B y) = B y := by
    rw [← boundedInd E ht, ← hB (indBB ht), boundedInd E ht, hy]
  have hInv : ‖B (R y)‖ ≤ a⁻¹ * ‖B y‖ := by
    rw [show R = E.bounded i from rfl, hB hi]
    exact wickVertexDyadic_norm_on_event E ht hi (inv_nonneg.mpr ha.le) hR hRight
  have hOut : ‖B (D x - a • x)‖ ≤ (a * η) * ‖B x‖ := by
    have hb := bbSub hg (bbConst (X := X) (a : ℂ))
    have he : B (D x - a • x) = E.bounded (g - fun _ : X => (a : ℂ)) (B x) := by
      rw [boundedSub E hg (bbConst (X := X) (a : ℂ)), map_sub, show D = E.bounded g from rfl,
        hB hg, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
        show (fun _ : X => (a : ℂ)) = (a : ℂ) • (1 : X → ℂ) by ext; simp,
        boundedSmul E _ bbOne, boundedOne]
      rfl
    rw [he]
    exact wickVertexDyadic_norm_on_event E hs hb (mul_nonneg ha.le hη) hDx hLeft
  have hIn : ‖B (a • R y - y)‖ ≤ η * ‖B y‖ := by
    have hc := bbSmul (a : ℂ) hi
    have hb := bbSub hc (bbOne (X := X))
    have he : B (a • R y - y) = E.bounded ((a : ℂ) • i - 1) (B y) := by
      rw [boundedSub E hc bbOne, map_sub, RCLike.real_smul_eq_coe_smul (K := ℂ),
        map_smul, show R = E.bounded i from rfl, hB hi, boundedSmul E _ hi, boundedOne]
      rfl
    rw [he]
    exact wickVertexDyadic_norm_on_event E ht hb hη hRy hRight
  exact wickVertexDyadic_relativeBlock U B D R ((boundedAdj E hg).trans (congrArg E.bounded hReal))
    hδ hη ha x y hInv hOut hIn (hU _ _) (hU _ _)

end QG.Scalar.Fields
