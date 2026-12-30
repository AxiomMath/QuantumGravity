import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpPrefix
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpFlow
import QG.Spectral.Interpolate

/-! The bounded operator exponential and the sharp upper-energy tail. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

variable {H : Hilbert}

local instance closingColourSpectralRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private def closingColourEnergyCap (D : ℝ) : C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk
    ⟨fun x => (min |x| D : ℝ), Complex.continuous_ofReal.comp
      (continuous_abs.min continuous_const)⟩ (D : ℂ) (by
        rw [coclosedCompact_eq_cocompact]
        apply tendsto_const_nhds.congr'
        filter_upwards [(isCompact_Icc (a := -D) (b := D)).compl_mem_cocompact] with t ht
        have he : D ≤ |t| := by
          by_contra! h
          exact ht ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
        simp [min_eq_right he])

def closingColourExpSymbol (D θ x : ℝ) : ℂ :=
  (Real.exp (θ * min x D) : ℝ)

private theorem closingColourExpSymbol_borel (D : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsBoundedBorel (closingColourExpSymbol D θ) := by
  refine ⟨by unfold closingColourExpSymbol; fun_prop, Real.exp (θ*D), fun x => ?_⟩
  rw [closingColourExpSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ)

/-- The algebra exponential of the clipped half-energy's adjoint square
is the same physical PVM multiplier used in the shell estimate. -/
theorem rareReturn_closing_colour_exp_readback (E : Spectrum H) (hE : E.nonnegative)
    {D θ : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) :
    let J := E.bounded (closingColourHalfEnergySymbol D)
    exp (θ • (J.adjoint * J)) = E.bounded (closingColourExpSymbol D θ) := by
  intro J
  let cap := closingColourEnergyCap D
  let ψ (x : ℝ) : ℂ := (min |x| D : ℝ)
  let φ := closingColourHalfEnergySymbol D
  have hφ := closingColourHalfEnergySymbol_borel D
  have hψ : IsBoundedBorel ψ := by
    refine ⟨by unfold ψ; fun_prop, D, fun x => ?_⟩
    exact (Complex.norm_real _).trans_le
      ((abs_of_nonneg (le_min (abs_nonneg _) hD)).trans_le (min_le_right _ _))
  have hJ : J.adjoint * J = compactCalculusMap E cap := by
    change (E.bounded φ).adjoint * E.bounded φ = _
    rw [boundedAdj E hφ, compactCalculusMap_apply]
    apply ContinuousLinearMap.ext
    intro v
    change E.bounded (star φ) (E.bounded φ v) = E.bounded ψ v
    rw [boundedMul E (bbStar hφ) hφ]
    refine boundedCongr E (bbMul (bbStar hφ) hφ) hψ ?_
    filter_upwards [positiveAE hE v] with x hx
    change conj (φ x) * φ x = ψ x
    simp only [φ, ψ, closingColourHalfEnergySymbol, Complex.conj_ofReal,
      ← Complex.ofReal_mul, abs_of_nonneg hx, max_eq_right (le_min hx hD)]
    rw [Real.mul_self_sqrt (le_min hx hD)]
  have hS : exp (θ • (J.adjoint * J)) = exp ((θ : ℂ) • compactCalculusMap E cap) := by
    rw [hJ, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hS, ← map_smul (compactCalculusMap E), ← NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
    (compactCalculusMap E) (compactCalculusMap_lipschitz E).continuous _
    ((NormedSpace.expSeries_radius_eq_top ℂ C(OnePoint ℝ, ℂ)).symm ▸ edist_lt_top _ _),
    compactCalculusMap_apply]
  have hEval (x : ℝ) : exp ((θ : ℂ) • cap) (OnePoint.some x) =
      (Real.exp (θ*min |x| D) : ℂ) := by
    rw [show exp ((θ : ℂ) • cap) (OnePoint.some x) =
      exp (((θ : ℂ) • cap) (OnePoint.some x)) from
        NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ContinuousMap.evalAlgHom ℂ ℂ (OnePoint.some x))
          (continuous_eval_const (OnePoint.some x)) _
          ((NormedSpace.expSeries_radius_eq_top ℂ C(OnePoint ℝ, ℂ)).symm ▸ edist_lt_top _ _),
      ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, Complex.ofReal_mul]
    rfl
  let g (x : ℝ) : ℂ := (Real.exp (θ * min |x| D) : ℝ)
  have hg : IsBoundedBorel g := by
    refine ⟨by unfold g; fun_prop, Real.exp (θ*D), fun x => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ)
  have hSym : ((exp ((θ : ℂ) • cap) : C(OnePoint ℝ, ℂ)) : OnePoint ℝ → ℂ) ∘
      OnePoint.some = g := funext hEval
  rw [hSym]
  apply ContinuousLinearMap.ext
  intro v
  refine boundedCongr E hg (closingColourExpSymbol_borel D hθ) ?_
  filter_upwards [positiveAE hE v] with x hx
  simp only [g, closingColourExpSymbol, abs_of_nonneg hx]

/-- Upper tail at a threshold below the clip, with the endpoints
chosen independently of the finite generator window. -/
theorem rareReturn_closing_colour_exp_window_tail (E : Spectrum H) (hE : E.nonnegative)
    (A : Op H) (hA : IsSelfAdjoint A) {C θ₀ D d b : ℝ} (hC : 0 ≤ C) (hθ₀ : 0 ≤ θ₀)
    (hD : 0 ≤ D) (hb : b ≤ D)
    (hBound : ∀ θ ∈ Icc (0 : ℝ) θ₀, ∀ x y : H.E,
      let G := E.bounded (closingColourExpSymbol D θ)
      let J := E.bounded (closingColourHalfEnergySymbol D)
      ‖⟪x, G (A y) - A (G y)⟫_ℂ‖ ≤ C*θ * (‖J x‖ * ‖J (G y)‖))
    (τ : ℝ) (u : H.E) (hu : E.P (Iic d) u = u) :
    ‖E.P (Ioi b) (exp (τ • (Complex.I • A)) u)‖ ≤
      Real.exp (θ₀*d - (θ₀ * Real.exp (-(|τ| * C)))*b) * ‖u‖ := by
  let J := E.bounded (closingColourHalfEnergySymbol D)
  let θ := θ₀ * Real.exp (-(|τ| * C))
  let G := E.bounded (closingColourExpSymbol D θ)
  let v := exp (τ • (Complex.I • A)) u
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  have hDeriv : ∀ a ∈ Icc (0 : ℝ) θ₀, ∀ x y : H.E,
      ‖⟪x, exp (a • (J.adjoint * J)) (A y) - A (exp (a • (J.adjoint * J)) y)⟫_ℂ‖ ≤
        C*a * (‖J x‖ * ‖J (exp (a • (J.adjoint * J)) y)‖) := by
    intro a ha x y
    rw [rareReturn_closing_colour_exp_readback E hE hD ha.1]
    exact hBound a ha x y
  have hContr := rareReturn_closing_colour_exp_contraction A J hA hC hθ₀ hDeriv τ u
  rw [rareReturn_closing_colour_exp_readback E hE hD hθ,
    rareReturn_closing_colour_exp_readback E hE hD hθ₀] at hContr
  have hInc : ‖E.bounded (closingColourExpSymbol D θ₀) u‖ ≤ Real.exp (θ₀*d) * ‖u‖ := by
    refine wickVertexDyadic_norm_on_event E measurableSet_Iic
      (closingColourExpSymbol_borel D hθ₀) (Real.exp_nonneg _) ?_ hu
    intro x hx
    rw [closingColourExpSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hx) hθ₀)
  let inv (x : ℝ) : ℂ := (Real.exp (-θ * max b (min x D)) : ℝ)
  have hi : IsBoundedBorel inv := by
    refine ⟨by unfold inv; fun_prop, Real.exp (-θ*b), fun x => ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (le_max_left b (min x D)) (neg_nonpos.mpr hθ))
  have hInv : E.P (Ioi b) (E.bounded inv (G v)) = E.P (Ioi b) v := by
    refine wickVertexDyadic_event_inverse E measurableSet_Ioi
      (closingColourExpSymbol_borel D hθ) hi ?_ v
    intro x hx
    change b < x at hx
    simp only [inv, closingColourExpSymbol, max_eq_right (le_min hx.le hb),
      ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hInvNorm (x : ℝ) : ‖inv x‖ ≤ Real.exp (-θ*b) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_left b (min x D)) (neg_nonpos.mpr hθ))
  calc
    ‖E.P (Ioi b) v‖ = ‖E.P (Ioi b) (E.bounded inv (G v))‖ := by rw [hInv]
    _ ≤ ‖E.bounded inv (G v)‖ := (fromSpectral E).toEvents.contract measurableSet_Ioi _
    _ ≤ Real.exp (-θ*b) * ‖G v‖ := ContinuousLinearMap.le_of_opNorm_le _
      (boundedNorm E hi (Real.exp_nonneg _) hInvNorm) _
    _ ≤ Real.exp (-θ*b) * (Real.exp (θ₀*d) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (hContr.trans hInc) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end QG.Scalar.Fields
