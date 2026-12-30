import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
import QG.Spectral.SparseDisplacement

/-! The lower free-energy edges of the visible carrier and of the outer
slab and conversion windows. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral
open private reached_prefix_wave_floor reached_prefix_level_zero
  from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

variable {c : Constants} {x : Realized c} {H : Hilbert}

/-- The visible energy in the outer carrier test is the sum on the modes
above the stated frequency. It is measured in the body energy units. -/
def rareReturn_outerVisibleEnergy (c : Constants) (cut : ℝ) {n : ℕ} (k : Shell n) : ℝ :=
  ∑ j, if cut ≤ frequency c (k j) then frequency c (k j) else 0

/-- A carrier projection supported on the visible threshold has the
same lower bound in the total spectrum, with the physical mass conversion. -/
theorem rareReturn_outer_visible_projection_zero {P : Op x.H} (hP : Body.project P)
    {cut d h : ℝ} (hh : h < c.mass*d) {v : x.H.E} (hv : boundedEnergy x h v)
    (hVisible : ∀ u n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (P u) k σ ≠ 0 → d ≤ rareReturn_outerVisibleEnergy c cut k) :
    P v = 0 := by
  refine reached_prefix_level_zero hh hv hP fun u => reached_prefix_wave_floor ?_
  intro n
  filter_upwards [hVisible u n] with k hk σ hσ
  refine (hk σ hσ).trans ?_
  unfold rareReturn_outerVisibleEnergy Body.energy
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hj
  · rfl
  · exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem outer_window_multiplier_zero (E : Spectrum H) {χ : ℝ → ℂ}
    (hχ : IsBoundedBorel χ) {h d : ℝ} (hd : h < d) (hAbove : ∀ e < d, χ e = 0)
    {v : H.E} (hv : E.P (Iic h) v = v) :
    E.bounded χ v = 0 := by
  have hProd : (fun e => χ e * ind (Iic h) e) = (fun _ : ℝ => (0 : ℂ)) := by
    funext e
    by_cases he : e ≤ h
    · simp [hAbove e (he.trans_lt hd)]
    · simp [ind, he]
  calc
    E.bounded χ v = E.bounded χ (E.P (Iic h) v) := congrArg _ hv.symm
    _ = E.bounded (fun _ : ℝ => (0 : ℂ)) v := by
      rw [← boundedInd E measurableSet_Iic, boundedMul E hχ (indBB measurableSet_Iic)]
      exact congrArg (fun f => E.bounded f v) hProd
    _ = 0 := (graphUnique (graphBounded E (bbConst (0 : ℂ)) v) (graphConst E v 0)).trans (zero_smul _ _)

/-- The symmetrized conversion term has one of its two original
right-hand energy windows in either order. This proves the kernel law
below both windows regardless of the intervening conversion operator. -/
theorem rareReturn_outer_conversion_kernel (E : Spectrum H) {χ χWide : ℝ → ℂ}
    (hχ : IsBoundedBorel χ) (hWide : IsBoundedBorel χWide) (G : Op H)
    {h d : ℝ} (hd : h < d) (hLower : ∀ e < d, χ e = 0)
    (hLowerWide : ∀ e < d, χWide e = 0) {v : H.E}
    (hv : E.P (Iic h) v = v) :
    E.bounded (fun e => χ e * χ e) (G (E.bounded χWide v)) +
      E.bounded χWide (G (E.bounded (fun e => χ e * χ e) v)) = 0 := by
  have h₀ := outer_window_multiplier_zero E hχ hd hLower hv
  have h₁ := outer_window_multiplier_zero E hWide hd hLowerWide hv
  have hSquare : E.bounded (fun e => χ e * χ e) v = 0 := by
    change E.bounded (χ * χ) v = 0
    rw [← boundedMul E hχ hχ, h₀, map_zero]
  rw [h₁, hSquare]
  simp only [map_zero, zero_add]

/-- Each of the slab colour terms compressed at both ends by its original
energy window vanishes below that window. -/
theorem rareReturn_outer_colour_slab_kernel (E : Spectrum H) {χ : ℝ → ℂ}
    (hχ : IsBoundedBorel χ) (G : Op H) {h d : ℝ} (hd : h < d)
    (hLower : ∀ e < d, χ e = 0) {v : H.E} (hv : E.P (Iic h) v = v) :
    E.bounded χ (G (E.bounded χ v)) = 0 := by
  rw [outer_window_multiplier_zero E hχ hd hLower hv, map_zero, map_zero]

end QG.Scalar.Fields
