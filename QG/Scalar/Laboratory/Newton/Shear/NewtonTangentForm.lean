import QG.Spectral.Core

/-! The real tangent form of a velocity projected to a bounded energy band. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Compressing to a free upper band gives a shifted graph at every
nonnegative order, priced at the actual ceiling. -/
theorem newton_projected_power {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (u : H.E) :
    E.graphBound p (E.P (Iic r) u) ((1 + r)^p * ‖u‖) := by
  let v := E.P (Iic r) u
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ Iic r := by
    rw [show v = E.P (Iic r) u from rfl, projLaw E measurableSet_Iic]
    exact ae_restrict_mem measurableSet_Iic
  have hBound : 0 ≤ (1 + r)^p := Real.rpow_nonneg (add_nonneg zero_le_one hr) p
  obtain ⟨a, ha, haN⟩ := graphOfDomination (powerMeas p) bbOne.1 (graphOne E v) hBound (by
    filter_upwards [positiveAE hE v, hSupport] with e he heR
    have he₀ : 0 ≤ 1 + e := add_nonneg zero_le_one he
    simpa only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg he₀ p),
      Pi.one_apply, norm_one, mul_one] using
      Real.rpow_le_rpow he₀ (add_le_add_right (show e ≤ r from heR) 1) hp)
  exact ⟨a,ha,haN.trans (mul_le_mul_of_nonneg_left
    ((fromSpectral E).toEvents.contract measurableSet_Iic u) hBound)⟩

/-- On a bounded band, the imaginary form against the doubled energy power
controls the real form of the projected velocity at the original power. -/
theorem newton_tangent_form {H : Hilbert} (c : Constants) {E : Spectrum H}
    (hE : E.nonnegative) {p r M : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    {v y K : H.E} (hv : E.P (Iic r) v = v) (hy : Graph (E.power p) v y)
    (h : ∀ b, Graph (E.power (p + p)) v b → |(⟪b, K⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2)
    (χ : ℝ) :
    let w := (-(Complex.I * ((c.hbar⁻¹ : ℝ) : ℂ))) • (E.P (Iic r) K) + (Complex.I * (χ : ℂ)) • v
    E.P (Iic r) w = w ∧ ∃ z, Graph (E.power p) w z ∧ |(⟪y, z⟫_ℂ).re| ≤ M * ‖y‖^2 := by
  intro w
  let P := E.P (Iic r)
  have hv' : P v = v := hv
  have hP : P * P = P := by
    change E.P (Iic r) * E.P (Iic r) = P
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hFixed (u : H.E) : P (P u) = P u := DFunLike.congr_fun hP u
  have hPower (q : ℝ) (hq : 0 ≤ q) (u : H.E) : ∃ a, Graph (E.power q) (P u) a :=
    (newton_projected_power hE hq hr u).imp fun _ h => h.1
  obtain ⟨u, hK⟩ := hPower p hp K
  obtain ⟨b, hb⟩ := hPower (p + p) (add_nonneg hp hp) v
  rw [hv'] at hb
  have hyb := (powerProduct hE hy p b).mpr hb
  have hbP : Graph (E.power (p + p)) v (P b) := by
    rw [← hv']
    exact projectionGraph (measurableSet_Iic (a := r)) (powerMeas (p + p)) hb
  have hFixedB : P b = b := graphUnique hbP hb
  have hSelf : IsSelfAdjoint P := E.symm (Iic r) measurableSet_Iic
  have hPair : ⟪y, u⟫_ℂ = ⟪b, K⟫_ℂ := calc
    _ = ⟪b, P K⟫_ℂ :=
      (symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hyb hK).symm
    _ = _ := by rw [← P.adjoint_inner_left, hSelf.adjoint_eq, hFixedB]
  let k := -(Complex.I * ((c.hbar⁻¹ : ℝ) : ℂ))
  let phase := Complex.I * (χ : ℂ)
  let z := k • u + phase • y
  have hw : w = k • P K + phase • v := rfl
  refine ⟨?_, z, ?_, ?_⟩
  · change P w = w
    rw [hw, map_add, map_smul, map_smul, hFixed K, hv']
  · exact graphMem.mpr ((E.power p).graph.add_mem
      ((E.power p).graph.smul_mem k (graphMem.mp hK))
      ((E.power p).graph.smul_mem phase (graphMem.mp hy)))
  · have hSelfIm : (⟪y, y⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) y
    have hReal : (⟪y, z⟫_ℂ).re = c.hbar⁻¹ * (⟪b, K⟫_ℂ).im := by
      simp only [z, k, phase, inner_add_right, inner_smul_right, hPair, Complex.add_re,
        neg_mul, Complex.neg_re, mul_assoc, Complex.I_mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hSelfIm, mul_zero,
        neg_zero, neg_neg]
    rw [hReal, abs_mul, abs_of_nonneg (inv_nonneg.mpr c.quantum.le)]
    calc
      _ ≤ c.hbar⁻¹ * (c.hbar * M * ‖y‖^2) :=
        mul_le_mul_of_nonneg_left (h b hb) (inv_nonneg.mpr c.quantum.le)
      _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ c.quantum.ne', one_mul]

end QG.Scalar.Laboratory
