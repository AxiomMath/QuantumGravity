import QG.Scalar.Fields.Probes.Moments.ResponseLowInterior

/-! Splitting the broad low incident band at a strength-dependent threshold. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_projection_three response_projection_contract response_projection_supported
  response_residual_add from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem response_broad_tail_power {B q : ℝ} (hB : 1 ≤ B) (hq : q ≤ 1)
    {v z : x.H.E} (hLower : ∀ᵐ r ∂x.F.energy.law v, B ≤ r)
    (hz : Graph (x.F.energy.power (46/15)) v z) :
    x.F.energy.graphBound q v (B^(-2 : ℝ) * ‖z‖) := by
  have hBp := zero_lt_one.trans_le hB
  apply graphOfDomination (powerMeas q) (powerMeas (46/15)) hz (by positivity)
  filter_upwards [hLower] with r hr
  have hr₁ : B ≤ 1+r := hr.trans (le_add_of_nonneg_left zero_le_one)
  have hBase := hBp.trans_le hr₁
  simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase.le _)]
  calc
    _ = (1+r)^(q-46/15) * (1+r)^(46/15 : ℝ) := by
      rw [← Real.rpow_add hBase, sub_add_cancel]
    _ ≤ B^(q-46/15) * (1+r)^(46/15 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hBp hr₁ (by linarith)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity)

private theorem response_broad_tail_residual (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b B : ℝ}
    (hb : b ≠ 0) (hB : 1 ≤ B) (hStrength : |b|⁻¹ ≤ Real.sqrt B)
    {v z : x.H.E} (hLower : ∀ᵐ r ∂x.F.energy.law v, B ≤ r)
    (hz : Graph (x.F.energy.power (46/15)) v z)
    (hSlope : ∀ y : x.H.E, Graph (x.F.energy.power 1) v y →
      ‖D L v‖ ≤ Real.sqrt B * ‖y‖) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖Canonical.residual w e s D L b v‖ ≤ ((3 + ‖k‖) / B) * ‖z‖ := by
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let O (t : ℝ) := quantumResponse w s L t v
  have hBp := zero_lt_one.trans_le hB
  have hInv₂ : (b^2)⁻¹ ≤ B := by
    rw [← sq_abs b, ← inv_pow, ← Real.sq_sqrt hBp.le]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hStrength 2
  obtain ⟨v₀, hv₀, hv₀N⟩ := response_broad_tail_power hB zero_le_one hLower hz
  rw [powerZero] at hv₀
  have hNorm : ‖v‖ ≤ B^(-2 : ℝ) * ‖z‖ := hv₀.symm ▸ hv₀N
  obtain ⟨y, hy, hyN⟩ := response_broad_tail_power hB le_rfl hLower hz
  have hD := (hSlope y hy).trans (mul_le_mul_of_nonneg_left hyN (Real.sqrt_nonneg B))
  have hVal : ‖O b - O 0‖ ≤ 2 * ‖v‖ := by
    simpa only [O, responseWord_norm, two_mul] using norm_sub_le (O b) (O 0)
  have hPow : B * B^(-2 : ℝ) = B⁻¹ := by
    rw [Real.rpow_neg hBp.le, Real.rpow_two]
    field_simp
  change ‖(b^2)⁻¹ • (O b - O 0 - b • D L v) - k • v‖ ≤ _
  rw [show (b^2)⁻¹ • (O b - O 0 - b • D L v) =
      (b^2)⁻¹ • (O b - O 0) - b⁻¹ • D L v by
    rw [smul_sub, smul_smul, show (b^2)⁻¹ * b = b⁻¹ by field_simp]]
  calc
    _ ≤ (‖(b^2)⁻¹ • (O b - O 0)‖ + ‖b⁻¹ • D L v‖) + ‖k • v‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ B * (2 * ‖v‖) + Real.sqrt B * (Real.sqrt B * (B^(-2 : ℝ) * ‖z‖)) +
        B * (‖k‖ * ‖v‖) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (b^2)⁻¹), abs_inv]
      exact add_le_add (add_le_add (mul_le_mul hInv₂ hVal (norm_nonneg _) hBp.le)
        (mul_le_mul hStrength hD (norm_nonneg _) (Real.sqrt_nonneg _)))
        (le_mul_of_one_le_left (by positivity) hB)
    _ ≤ B * (2 * (B^(-2 : ℝ) * ‖z‖)) + Real.sqrt B * (Real.sqrt B * (B^(-2 : ℝ) * ‖z‖)) +
        B * (‖k‖ * (B^(-2 : ℝ) * ‖z‖)) := by gcongr
    _ = (3 + ‖k‖) * (B * B^(-2 : ℝ)) * ‖z‖ := by
      rw [← mul_assoc (Real.sqrt B) (Real.sqrt B), ← pow_two, Real.sq_sqrt hBp.le]
      ring
    _ = _ := by rw [hPow, div_eq_mul_inv]

theorem response_broad_low_graph (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b B δ : ℝ}
    (hb : b ≠ 0) (hD : SlopeAt w s L (D L))
    (hB : 1 ≤ B) (hStrength : |b|⁻¹ ≤ Real.sqrt B) (hCap : B ≤ L^(2/3 : ℝ))
    (hδ : 0 ≤ δ)
    (hLow : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ B) →
      Graph (x.F.energy.power (46/15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ δ * ‖z‖)
    (hSlope : ∀ v y : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc B (L^(2/3 : ℝ))) →
      Graph (x.F.energy.power 1) v y → ‖D L v‖ ≤ Real.sqrt B * ‖y‖)
    {v z : x.H.E} (hBand : ∀ᵐ r ∂x.F.energy.law v, r ≤ L^(2/3 : ℝ))
    (hz : Graph (x.F.energy.power (46/15)) v z) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖Canonical.residual w e s D L b v‖ ≤ (δ + (3 + ‖k‖) / B) * ‖z‖ := by
  let A := x.F.energy
  let T := L^(2/3 : ℝ)
  let v₁ := A.P (Iic B) v
  let v₂ := A.P (Ioc B T) v
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  have hZero : A.P (Ioi T) v = 0 := (lawZero A measurableSet_Ioi v).mp (by
    change A.law v {r | T < r} = 0
    simpa only [not_le] using ae_iff.mp hBand)
  have hDecomp : v₁ + v₂ = v := by
    simpa only [v₁, v₂, hZero, add_zero] using response_projection_three A (L := T) hCap v
  have hg₁ := projectionGraph (measurableSet_Iic (a := B)) (powerMeas (46/15)) hz
  have hg₂ := projectionGraph (measurableSet_Ioc (a := B) (b := T)) (powerMeas (46/15)) hz
  have hDom := powerDomainAnti (freeOrbit x.F c.quantum).positive (by norm_num : (23/15 : ℝ) ≤ 46/15)
  have hSum := response_residual_add w e s D (b := b) hD (hDom hg₁.choose) (hDom hg₂.choose)
  change Canonical.residual w e s D L b (v₁ + v₂) = _ at hSum
  rw [hDecomp] at hSum
  change ‖Canonical.residual w e s D L b v‖ ≤ (δ + (3 + ‖k‖) / B) * ‖z‖
  rw [hSum, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hLow v₁ _ (response_projection_supported A measurableSet_Iic v) hg₁).trans
      (mul_le_mul_of_nonneg_left (response_projection_contract A measurableSet_Iic z) hδ)
  · have hST := response_projection_supported A (measurableSet_Ioc (a := B) (b := T)) v
    have hTail := response_broad_tail_residual w e s D hb hB hStrength
      (hST.mono fun _ hr => hr.1.le) hg₂ (fun y hy => hSlope v₂ y hST hy)
    exact hTail.trans (mul_le_mul_of_nonneg_left (response_projection_contract A measurableSet_Ioc z)
      (by have := zero_lt_one.trans_le hB; positivity))

/-- The comparison on the subband through `B` extends to the broad low
band with an inverse-threshold error from the remaining incident spectrum. -/
theorem response_broad_low (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b B δ : ℝ}
    (_hL : 1 ≤ L) (hb : b ≠ 0) (hD : SlopeAt w s L (D L))
    (hB : 1 ≤ B) (hStrength : |b|⁻¹ ≤ Real.sqrt B) (hCap : B ≤ L^(2/3 : ℝ))
    (hδ : 0 ≤ δ)
    (hLow : ∀ v : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ B) →
      ‖Canonical.residual w e s D L b v‖ ≤ δ * ‖v‖)
    (hSlope : ∀ v y : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc B (L^(2/3 : ℝ))) →
      Graph (x.F.energy.power 1) v y → ‖D L v‖ ≤ Real.sqrt B * ‖y‖)
    {v z : x.H.E} (hBand : ∀ᵐ r ∂x.F.energy.law v, r ≤ L^(2/3 : ℝ))
    (hz : Graph (x.F.energy.power (46/15)) v z) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖Canonical.residual w e s D L b v‖ ≤ (δ + (3 + ‖k‖) / B) * ‖z‖ := by
  refine response_broad_low_graph w e s D hb hD hB hStrength hCap hδ ?_ hSlope hBand hz
  intro u y hu hy
  obtain ⟨v₀, hv₀, hn⟩ := powerMono (freeOrbit x.F c.quantum).positive
    (by norm_num : (0 : ℝ) ≤ 46/15) hy
  rw [powerZero] at hv₀
  rw [← hv₀] at hn
  exact (hLow u hu).trans (mul_le_mul_of_nonneg_left hn hδ)

end QG.Scalar.Fields
