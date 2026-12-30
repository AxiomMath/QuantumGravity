import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

/-! On the second part of the physical low band the response bounds
use a retained probe minus identity. The graph transfer uses the actual
incident spectrum and the direct rates at the lower edge. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_norm_of_form response_projection_three response_projection_contract
  response_projection_supported response_residual_add from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {c : Constants} {x : Realized c}

private theorem response_lowInterior_power {L q : ℝ} (hL : 1 ≤ L) (hq : q ≤ 46 / 15)
    {v z : x.H.E} (hLower : ∀ᵐ r ∂x.F.energy.law v, L ^ (2 / 3 : ℝ) ≤ r)
    (hz : Graph (x.F.energy.power (46 / 15)) v z) :
    x.F.energy.graphBound q v (L ^ ((2 / 3) * (q - 46 / 15)) * ‖z‖) := by
  have hpL := zero_lt_one.trans_le hL
  have hR : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hpL _
  apply graphOfDomination (powerMeas q) (powerMeas (46 / 15)) hz (by positivity)
  filter_upwards [hLower] with r hr
  have hBase : 0 < 1 + r := by linarith [hR]
  simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase.le _)]
  calc
    (1 + r) ^ q = (1 + r) ^ (q - 46 / 15) * (1 + r) ^ (46 / 15 : ℝ) := by
      rw [← Real.rpow_add hBase, sub_add_cancel]
    _ ≤ (L ^ (2 / 3 : ℝ)) ^ (q - 46 / 15) * (1 + r) ^ (46 / 15 : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR (by linarith) (sub_nonpos.mpr hq)) (by positivity)
    _ = _ := by rw [Real.rpow_mul hpL.le]

/-- In the range above `L^(2/3)` and through `L^(9/10)`, the signed
    second form charged in incident order `3/2` gives `L^(-2/45)` decay. -/
theorem response_lowInterior_small_residual (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b M : ℝ}
    (hL : 1 ≤ L) (hb : b ≠ 0) (hM : 0 ≤ M) (hD : SlopeAt w s L (D L))
    {v z : x.H.E}
    (hBand : ∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc (L ^ (2 / 3 : ℝ)) (L ^ (9 / 10 : ℝ)))
    (hz : Graph (x.F.energy.power (46 / 15)) v z)
    (hSecond : ∀ a y : x.H.E, Graph (x.F.energy.power (3 / 2)) v y →
      ResponseSecondFormBound w e s L b a v (M * L * ‖a‖ * ‖y‖)) :
    ‖Canonical.residual w e s D L b v‖ ≤ M * L ^ (-(2 / 45) : ℝ) * ‖z‖ := by
  have hLp := zero_lt_one.trans_le hL
  have hDom := powerDomainAnti (freeOrbit x.F c.quantum).positive
    (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15) hz.choose
  obtain ⟨y, hy, hyn⟩ := response_lowInterior_power hL (by norm_num : (3 / 2 : ℝ) ≤ 46 / 15)
    (hBand.mono fun _ h => h.1.le) hz
  apply response_norm_of_form (by positivity)
  intro a
  have hs := hSecond a y hy
  refine (response_residual_of_centered_second_form w e s D hb hD a v hDom
    (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2)).trans ?_
  calc
    _ ≤ M * L * ‖a‖ * (L ^ ((2 / 3) * (3 / 2 - 46 / 15) : ℝ) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hyn (by positivity)
    _ = _ := by
      rw [show M * L * ‖a‖ * (L ^ ((2 / 3) * (3 / 2 - 46 / 15) : ℝ) * ‖z‖) =
          ‖a‖ * (M * (L ^ (1 : ℝ) * L ^ ((2 / 3) * (3 / 2 - 46 / 15) : ℝ)) * ‖z‖) by
            rw [Real.rpow_one]; ring,
        ← Real.rpow_add hLp]
      norm_num

/-- At strengths at least `1 / L`, the same band uses the norm-one
    values and the exact slope charged in incident order one. The terms
    decay at `L^(-2/45)` and `L^(-17/45)`, respectively. -/
theorem response_lowInterior_large_residual (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b C : ℝ}
    (hL : 1 ≤ L) (hb : 1 / L ≤ |b|) (hC : 0 ≤ C)
    {v z : x.H.E}
    (hBand : ∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc (L ^ (2 / 3 : ℝ)) (L ^ (9 / 10 : ℝ)))
    (hz : Graph (x.F.energy.power (46 / 15)) v z)
    (hSlope : ∀ y : x.H.E, Graph (x.F.energy.power 1) v y → ‖D L v‖ ≤ C * ‖y‖) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖Canonical.residual w e s D L b v‖ ≤
      ((2 + ‖k‖) * L ^ (-(2 / 45) : ℝ) + C * L ^ (-(17 / 45) : ℝ)) * ‖z‖ := by
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let O (t : ℝ) := quantumResponse w s L t v
  have hLp := zero_lt_one.trans_le hL
  have hAbs : 0 < |b| := (div_pos zero_lt_one hLp).trans_le hb
  have hb₀ := abs_pos.mp hAbs
  have hInv : |b|⁻¹ ≤ L := by
    simpa only [one_div, inv_inv] using inv_anti₀ (div_pos zero_lt_one hLp) hb
  have hInv₂ : (b ^ 2)⁻¹ ≤ L ^ 2 := by
    rw [← sq_abs b, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hAbs.le) hInv 2
  have hLower := hBand.mono fun _ hr => hr.1.le
  have hNorm := response_highBand_norm x.F.energy (Real.rpow_pos_of_pos hLp (2 / 3 : ℝ))
    (by norm_num : 0 ≤ (46 / 15 : ℝ)) hLower hz
  rw [← Real.rpow_mul hLp.le] at hNorm
  obtain ⟨y, hy, hyn⟩ := response_lowInterior_power hL (by norm_num : (1 : ℝ) ≤ 46 / 15)
    hLower hz
  have hD := (hSlope y hy).trans (mul_le_mul_of_nonneg_left hyn hC)
  have hVal : ‖O b - O 0‖ ≤ 2 * ‖v‖ := by
    simpa only [O, responseWord_norm, two_mul] using norm_sub_le (O b) (O 0)
  change ‖(b ^ 2)⁻¹ • (O b - O 0 - b • D L v) - k • v‖ ≤ _
  rw [show (b ^ 2)⁻¹ • (O b - O 0 - b • D L v) =
      (b ^ 2)⁻¹ • (O b - O 0) - b⁻¹ • D L v by
    rw [smul_sub, smul_smul, show (b ^ 2)⁻¹ * b = b⁻¹ by field_simp]]
  have hOne : (1 : ℝ) ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  calc
    _ ≤ (‖(b ^ 2)⁻¹ • (O b - O 0)‖ + ‖b⁻¹ • D L v‖) + ‖k • v‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ L ^ (2 : ℕ) * (2 * ‖v‖) + L * (C * (L ^ ((2 / 3) * (1 - 46 / 15) : ℝ) * ‖z‖)) +
        L ^ (2 : ℕ) * (‖k‖ * ‖v‖) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (b ^ 2)⁻¹), abs_inv]
      exact add_le_add (add_le_add (mul_le_mul hInv₂ hVal (norm_nonneg _) (by positivity))
        (mul_le_mul hInv hD (norm_nonneg _) hLp.le))
        (le_mul_of_one_le_left (by positivity) hOne)
    _ = (2 + ‖k‖) * L ^ (2 : ℕ) * ‖v‖ + C * (L * L ^ ((2 / 3) * (1 - 46 / 15) : ℝ)) * ‖z‖ := by
      ring
    _ ≤ (2 + ‖k‖) * L ^ (2 : ℕ) * (L ^ ((2 / 3) * -(46 / 15) : ℝ) * ‖z‖) +
        C * (L * L ^ ((2 / 3) * (1 - 46 / 15) : ℝ)) * ‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hNorm
        (show 0 ≤ (2 + ‖k‖) * L ^ (2 : ℕ) by positivity)) le_rfl
    _ = _ := by
      have hPower : L * L ^ ((2 / 3) * (1 - 46 / 15) : ℝ) = L ^ (-(17 / 45) : ℝ) := by
        calc
          _ = L ^ (1 : ℝ) * L ^ ((2 / 3) * (1 - 46 / 15) : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hLp]; norm_num
      rw [← Real.rpow_two, hPower]
      rw [show (2 + ‖k‖) * L ^ (2 : ℝ) * (L ^ ((2 / 3) * -(46 / 15) : ℝ) * ‖z‖) =
          (2 + ‖k‖) * (L ^ (2 : ℝ) * L ^ ((2 / 3) * -(46 / 15) : ℝ)) * ‖z‖ by ring,
          ← Real.rpow_add hLp]
      norm_num [k]
      ring


/-- The remaining low-band comparisons can be supplied on the two exact
    spectral subbands separated at `L^(2/3)`. No components of the vector
    above the low-band cap are used. -/
theorem response_lowBand_of_interior (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b C₁ C₂ : ℝ} (hL : 1 ≤ L)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : SlopeAt w s L (D L))
    (h₁ : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ L ^ (2 / 3 : ℝ)) →
      Graph (x.F.energy.power (46 / 15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C₁ * ‖z‖)
    (h₂ : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc (L ^ (2 / 3 : ℝ)) (L ^ (9 / 10 : ℝ))) →
      Graph (x.F.energy.power (46 / 15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C₂ * ‖z‖)
    {v z : x.H.E} (hBand : ∀ᵐ r ∂x.F.energy.law v, r ≤ L ^ (9 / 10 : ℝ))
    (hz : Graph (x.F.energy.power (46 / 15)) v z) :
    ‖Canonical.residual w e s D L b v‖ ≤ (C₁ + C₂) * ‖z‖ := by
  let A := x.F.energy
  let R := L ^ (2 / 3 : ℝ)
  let T := L ^ (9 / 10 : ℝ)
  let v₁ := A.P (Iic R) v
  let v₂ := A.P (Ioc R T) v
  have hRT : R ≤ T := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hZero : A.P (Ioi T) v = 0 := (lawZero A measurableSet_Ioi v).mp (by
    change A.law v (Ioi T) = 0
    change A.law v {r | T < r} = 0
    simpa only [not_le] using ae_iff.mp hBand)
  have hDecomp : v₁ + v₂ = v := by
    simpa only [v₁, v₂, hZero, add_zero] using response_projection_three A hRT v
  have hg₁ := projectionGraph (measurableSet_Iic (a := R)) (powerMeas (46 / 15)) hz
  have hg₂ := projectionGraph (measurableSet_Ioc (a := R) (b := T)) (powerMeas (46 / 15)) hz
  have hDom := powerDomainAnti (freeOrbit x.F c.quantum).positive
    (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15)
  have hSum := response_residual_add w e s D (b := b) hD (hDom hg₁.choose) (hDom hg₂.choose)
  change Canonical.residual w e s D L b (v₁ + v₂) = _ at hSum
  rw [hDecomp] at hSum
  rw [hSum, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (h₁ v₁ _ (response_projection_supported A measurableSet_Iic v) hg₁).trans
      (mul_le_mul_of_nonneg_left (response_projection_contract A measurableSet_Iic z) hC₁)
  · exact (h₂ v₂ _ (response_projection_supported A measurableSet_Ioc v) hg₂).trans
      (mul_le_mul_of_nonneg_left (response_projection_contract A measurableSet_Ioc z) hC₂)

end QG.Scalar.Fields
