import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentComparison
import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentEnergy

/-! Angular barrier comparison with arbitrary monotone allowed tails. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

/-- A positive level below both interior sample values admits two turning points
when the potential is unimodal and tends to zero at both ends. -/
theorem exists_turning_points {V : ℝ → ℝ} {M a b k₂ : ℝ}
    (hV : Continuous V) (hleft : Tendsto V atBot (𝓝 0)) (hright : Tendsto V atTop (𝓝 0))
    (hmono : MonotoneOn V (Iic M)) (hanti : AntitoneOn V (Ici M))
    (hk₂ : 0 < k₂) (ha : k₂ < V a) (hb : k₂ < V b) :
    ∃ L R, V L = k₂ ∧ V R = k₂ ∧ L ≤ a ∧ b ≤ R ∧
      MonotoneOn V (Iic L) ∧ AntitoneOn V (Ici R) ∧ ∀ x ∈ Icc L R, k₂ ≤ V x := by
  have hM : k₂ < V M := by
    rcases le_total a M with ham | hma
    · exact ha.trans_le (hmono ham (mem_Iic.mpr le_rfl) ham)
    · exact ha.trans_le (hanti (mem_Ici.mpr le_rfl) hma hma)
  obtain ⟨u, hu, hVu⟩ := ((eventually_le_atBot M).and
    (hleft.eventually (gt_mem_nhds hk₂))).exists
  obtain ⟨v, hv, hVv⟩ := ((eventually_ge_atTop M).and
    (hright.eventually (gt_mem_nhds hk₂))).exists
  have hcu : ContinuousOn V (Icc u M) := hV.continuousOn
  have hcv : ContinuousOn V (Icc M v) := hV.continuousOn
  obtain ⟨L, hLu, hLV⟩ := hcu.surjOn_Icc ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ ⟨hVu.le, hM.le⟩
  obtain ⟨R, hRv, hRV⟩ := hcv.surjOn_Icc ⟨hv, le_rfl⟩ ⟨le_rfl, hv⟩ ⟨hVv.le, hM.le⟩
  refine ⟨L, R, hLV, hRV, ?_, ?_, hmono.mono (Iic_subset_Iic.mpr hLu.2),
    hanti.mono (Ici_subset_Ici.mpr hRv.1), ?_⟩
  · by_contra! h
    have haM := h.le.trans hLu.2
    have hle := hmono haM hLu.2 h.le
    linarith
  · by_contra! h
    have hMb := hRv.1.trans h.le
    have hle := hanti hRv.1 hMb h.le
    linarith
  · intro x hx
    rcases le_total x M with hxm | hmx
    · rw [← hLV]
      exact hmono hLu.2 hxm hx.1
    · rw [← hRV]
      exact hanti hmx hRv.1 hx.2

/-- The Wronskian converts growth across the forbidden region into a bound
on the inverse outgoing amplitude. -/
theorem evanescent_of_turning {V : ℝ → ℝ} {χ : Wave} {A B : ℂ}
    {z L a b R κ : ℝ} (hz : 0 < z) (hκ : 0 < κ)
    (hLa : L ≤ a) (hab : a < b) (hbR : b ≤ R)
    (hχ : ContDiff ℝ 2 χ) (hV : Differentiable ℝ V)
    (hEq : ∀ u, -iteratedDeriv 2 χ u + V u * χ u = (z : ℂ)^2 * χ u)
    (hVL : Tendsto V atBot (𝓝 0)) (hVR : Tendsto V atTop (𝓝 0))
    (hin : asymptote χ z atBot 1 0) (hout : asymptote χ z atTop A B)
    (hmono : MonotoneOn V (Iic L)) (hanti : AntitoneOn V (Ici R))
    (hL : V L = z^2) (hR : V R = z^2) (hf : ∀ u ∈ Icc L R, z^2 ≤ V u)
    (hcore : ∀ u ∈ Icc a b, κ^2 ≤ V u - z^2) :
    ‖A⁻¹‖^2 ≤ 8 * z^2 / (κ * Real.sinh (κ * (b - a)))^2 := by
  let p := deriv χ L
  let y : ℝ → ℝ := fun u => -(conj p * χ u).im / z
  let v : ℝ → ℝ := fun u => -(conj p * deriv χ u).im / z
  let H := κ * Real.sinh (κ * (b - a))
  have hH : 0 < H := mul_pos hκ (Real.sinh_pos_iff.mpr (mul_pos hκ (sub_pos.mpr hab)))
  have hχd := hχ.differentiable (by decide)
  have hfl := flux hz hχ hEq hin hout
  have hA : 0 < ‖A‖^2 := by nlinarith [sq_nonneg ‖B‖]
  have hy (u : ℝ) : HasDerivAt y (v u) u :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt u ((hχd u).hasDerivAt.const_mul (conj p))).neg
      ).div_const z
  have hv (u : ℝ) : HasDerivAt v ((V u - z^2) * y u) u := by
    have hd := (hasDerivAt_jost_deriv hχ hEq u).const_mul (conj p)
    have hh := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd).neg).div_const z
    convert hh using 1
    · ext x
      rfl
    · have he : ((V u : ℂ) - (z : ℂ)^2) = ((V u - z^2 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, ← mul_assoc, mul_comm (conj p), mul_assoc, Complex.imCLM_apply,
        Complex.im_ofReal_mul]
      dsimp only [y]
      ring
  have hyL : y L = 1 := by
    have ha : (conj p * χ L).im = -(conj (χ L) * p).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hb : (conj (χ L) * p).im = z := current_eq hχ hEq hin L
    simp only [y, ha, hb, neg_neg, div_self hz.ne']
  have hvL : v L = 0 := by
    change -(conj p * p).im / z = 0
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, neg_zero, zero_div]
  have hvR : H ≤ v R := forbidden_derivative_lower hLa hab.le hbR hκ
    hy hv hyL hvL (fun u hu => sub_nonneg.mpr (hf u hu)) hcore
  have hIm : (conj p * deriv χ R).im = -(z * v R) := by
    dsimp only [v]
    field_simp
  have hWr : z * H ≤ ‖deriv χ L‖ * ‖deriv χ R‖ := calc
    z * H ≤ z * v R := mul_le_mul_of_nonneg_left hvR hz.le
    _ = |(conj p * deriv χ R).im| := by
      rw [hIm, abs_neg, abs_of_nonneg (mul_nonneg hz.le (hH.le.trans hvR))]
    _ ≤ ‖conj p * deriv χ R‖ := Complex.abs_im_le_norm _
    _ = ‖deriv χ L‖ * ‖deriv χ R‖ := by rw [norm_mul, Complex.norm_conj]
  have hle := left_turning_derivative_sq hχ hV hEq hVL hin hmono hL
  have hre := right_turning_derivative_sq hχ hV hEq hVR hout hanti hR
  have hAB : ‖A‖^2 + ‖B‖^2 ≤ 2 * ‖A‖^2 := by linarith
  have hprod : z^2 * H^2 ≤ z^2 * (8 * z^2 * ‖A‖^2) := calc
    z^2 * H^2 = (z * H)^2 := by ring
    _ ≤ (‖deriv χ L‖ * ‖deriv χ R‖)^2 := pow_le_pow_left₀ (by positivity) hWr _
    _ = ‖deriv χ L‖^2 * ‖deriv χ R‖^2 := by rw [mul_pow]
    _ ≤ (2 * z^2) * (2 * z^2 * (‖A‖^2 + ‖B‖^2)) :=
      mul_le_mul hle hre (sq_nonneg _) (by positivity)
    _ ≤ (2 * z^2) * (2 * z^2 * (2 * ‖A‖^2)) := by gcongr
    _ = z^2 * (8 * z^2 * ‖A‖^2) := by ring
  have hsq : H^2 ≤ 8 * z^2 * ‖A‖^2 := le_of_mul_le_mul_left hprod (by positivity)
  change ‖A⁻¹‖^2 ≤ 8 * z^2 / H^2
  rw [norm_inv, inv_pow, le_div_iff₀ (by positivity : 0 < H^2), mul_comm,
    ← div_eq_mul_inv, div_le_iff₀ hA]
  exact hsq

end QG.Scalar.Barriers
