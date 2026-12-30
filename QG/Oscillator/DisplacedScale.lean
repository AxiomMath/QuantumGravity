import QG.Oscillator.NumberScale
import QG.Oscillator.DisplacedDomain

/-! Uniform Weyl displacement bounds on the integer number graphs. -/

noncomputable section

open MeasureTheory

namespace QG.Oscillator
open ScalarModel Spectral

variable {n g s : ℕ} {hbar : ℝ} {H : Hilbert}

/-- Bounded projected displacements act uniformly on every integer number graph. -/
theorem disp_number_bound (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s))
    (k : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Label, ‖B.project z.1‖ ≤ R → ‖B.project z.2‖ ≤ R →
      ∀ v y, Graph (numberOp hh U k) v y →
        ∃ t, Graph (numberOp hh U k) (disp hh B U z v) t ∧ ‖t‖ ≤ C * ‖y‖ := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, one_pos, fun z _ _ v y hy => ?_⟩
    have hv := (numberOp_zero hh U v y).mp hy
    subst y
    exact ⟨disp hh B U z v, (numberOp_zero hh U _ _).mpr rfl, by simp⟩
  by_cases hn : 0 < g + s
  swap
  · have hz (x : Slice) : B.project x = 0 := by
      ext j : 1
      have hlt := j.isLt
      omega
    have hd (z : Label) (v : H.E) : disp hh B U z v = v := by
      apply U.injective
      simp only [disp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
        hz, weylCoord_zero]
    exact ⟨1, one_pos, fun z _ _ v y hy => ⟨y, by rwa [hd], by simp⟩⟩
  let q := Geometry.radialList (g + s) k 1
  have hq : ∀ a ∈ q, a.2.length ≤ 2 * k := fun a ha => (Geometry.radialList_degree ha).le
  let e (m : Occupation (g + s)) := radialEigen hbar (g + s) k (level m)
  let A := (basisSpectrum (occupationBasis hh U) e).operator
  have hA : IsSelfAdjoint A := (basisSpectrum (occupationBasis hh U) e).real id measurable_id
  have hqweight : polyQuant hbar q = weight hh U e := by
    change polyQuant hbar (Geometry.radialList (g + s) k 1) = _
    rw [polyQuant_eq_weyl, radial_symbol, Complex.ofReal_one, one_smul, radial_weight hh U]
  have hcore : OnCore A U hbar (fun f w => Represents U w (quantize hbar q f)) := by
    apply (onCore_iff hh U A q).mpr
    simp only [hqweight]
    exact weight_core hh U e
  obtain ⟨M, hM, hshift⟩ := shiftQuant_bound hh U q (2 * k) hq R hR
  let c := (hbar / 2)^k
  have hc : 0 < c := by dsimp [c]; positivity
  have hcomp (m : Occupation (g + s)) : |powerWeight k m| ≤ c⁻¹ * |e m| := by
    rw [abs_of_pos (powerWeight_pos _ _), abs_of_nonneg (radialEigen_nonneg hh _ _ _)]
    have he : c * powerWeight k m ≤ e m := radialEigen_lower hh hn k (level m)
    have hb := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hb
  refine ⟨2 * c⁻¹ * (M + 1), by positivity, fun z hx hp v y hy => ?_⟩
  let r := offset (B.project z.1) (B.project z.2)
  have hr : ∀ w, |r w| ≤ R := by
    intro w
    cases w with
    | inl j =>
      change |B.project z.1 j| ≤ _
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (B.project z.1) j).trans hx
    | inr j =>
      change |B.project z.2 j| ≤ _
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (B.project z.2) j).trans hp
  let D := (disp hh B U z).toContinuousLinearEquiv.toContinuousLinearMap
  let i := core hh U
  let a := i.comp (weight hh U (powerWeight k))
  let b := D.toLinearMap.comp (i.comp (shiftQuant hbar r q))
  have hgraph (p : CorePoly (g + s)) : Graph A (D (i p)) (b p) :=
    displaced_core_graph hh B U q hA hcore z p
  have hbound (p : CorePoly (g + s)) : ‖b p‖ ≤ (M + 1) * (‖a p‖ + ‖i p‖) := by
    change ‖disp hh B U z (core hh U (shiftQuant hbar r q p))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    have hs := hshift r hr p
    rw [halfWeight_even] at hs
    exact hs.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by positivity))
  have hyc := (numberOp_core hh U k v y).mp hy
  obtain ⟨w, hw, hwle⟩ := graph_transfer_of_core_bound hA.isClosed i a b D (M + 1) hgraph hbound hyc
  obtain ⟨t, ht, htle⟩ := weight_graph_dominated hh U (inv_nonneg.mpr hc.le) hcomp hw
  refine ⟨t, by rwa [numberOp_eq], ?_⟩
  calc
    ‖t‖ ≤ c⁻¹ * ‖w‖ := htle
    _ ≤ c⁻¹ * ((M + 1) * (‖y‖ + ‖v‖)) := mul_le_mul_of_nonneg_left hwle (by positivity)
    _ ≤ c⁻¹ * ((M + 1) * (‖y‖ + ‖y‖)) := by
      gcongr
      exact numberGraph_norm_le hh U k hy
    _ = 2 * c⁻¹ * (M + 1) * ‖y‖ := by ring

end QG.Oscillator
