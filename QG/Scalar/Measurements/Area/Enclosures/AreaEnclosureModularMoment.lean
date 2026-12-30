import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake

/-! The enclosure form bounds in Volume III, from its spectral norm estimates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private areaEnclosureProjection_contract from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureLayerCake
open private boundedAdd from QG.Spectral.Continuous

variable {H : Hilbert}

private theorem areaEnclosureProjection_split (A : Spectrum H) (t : ℝ) (v : H.E) :
    A.P (Iic t) v + A.P (Ioi t) v = v := by
  have h : ind (Iic t) + ind (Ioi t) = (1 : ℝ → ℂ) := by
    funext x
    by_cases hx : x ≤ t
    · simp [ind, hx, not_lt_of_ge hx]
    · simp [ind, hx, lt_of_not_ge hx]
  rw [← boundedInd A measurableSet_Iic, ← boundedInd A measurableSet_Ioi,
    ← boundedAdd _ (indBB measurableSet_Iic) (indBB measurableSet_Ioi), h, boundedOne]

/-- The off-diagonal estimate `ent-small-energy-large-modular` implies
the positive first moment bound on the same spectral laws. The free
parameter `a` is the fraction of the modular threshold used for the
low radial-momentum cut. -/
theorem areaEnclosure_positiveMoment_of_offDiagonal (K P : Spectrum H)
    {D b r a U : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (ha : 0 < a)
    (hSlope : b * a ≤ r / 2) (hU : 1 ≤ U) (hCut : 1 ≤ a * U)
    (hLeak : ∀ T ≥ (1 : ℝ), ∀ t ≥ (1 : ℝ),
      ‖K.P (Ioi t) * P.P (Iic T)‖ ≤ D * Real.exp (b*T-r*t)) (v : H.E) :
    areaEnclosurePositiveMoment K v ≤
      ENNReal.ofReal (U + 2 * D^2 / r) * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal (2 / a) * areaEnclosurePositiveMoment P v := by
  apply areaEnclosure_positiveMoment_of_tail K P (zero_le_one.trans hU) ha hr v
  intro t ht
  have hT : 1 ≤ a*t := hCut.trans (mul_le_mul_of_nonneg_left ht.le ha.le)
  have ht₁ : 1 ≤ t := hU.trans ht.le
  have hExp : b * (a*t) - r*t ≤ -r * (t-U) / 2 := by
    calc
      _ = (b*a-r)*t := by ring
      _ ≤ (-r/2)*t := mul_le_mul_of_nonneg_right (by linarith only [hSlope])
        (zero_le_one.trans ht₁)
      _ ≤ _ := by nlinarith only [mul_nonneg hr.le (zero_le_one.trans hU)]
  calc
    _ = ‖K.P (Ioi t) (P.P (Iic (a*t)) v + P.P (Ioi (a*t)) v)‖ := by
      rw [areaEnclosureProjection_split]
    _ ≤ ‖K.P (Ioi t) (P.P (Iic (a*t)) v)‖ + ‖K.P (Ioi t) (P.P (Ioi (a*t)) v)‖ := by
      rw [map_add]
      exact norm_add_le _ _
    _ ≤ (D * Real.exp (b * (a*t) - r*t)) * ‖v‖ + ‖P.P (Ioi (a*t)) v‖ := by
      apply add_le_add
      · exact (K.P (Ioi t) * P.P (Iic (a*t))).le_of_opNorm_le (hLeak (a*t) hT t ht₁) v
      · exact areaEnclosureProjection_contract K _ measurableSet_Ioi
    _ ≤ _ := by
      rw [add_comm ((D * Real.exp (b * (a*t) - r*t)) * ‖v‖)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hD) (norm_nonneg v)) _

/-- An explicit choice of low-momentum fraction uses only the constants in
the original off-diagonal estimate. -/
theorem areaEnclosure_positiveMoment_of_exponentialLeakage (K P : Spectrum H)
    {D b r : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hr : 0 < r)
    (hLeak : ∀ T ≥ (1 : ℝ), ∀ t ≥ (1 : ℝ),
      ‖K.P (Ioi t) * P.P (Iic T)‖ ≤ D * Real.exp (b*T-r*t)) (v : H.E) :
    let a := r / (2 * (1 + b))
    let U := max 1 a⁻¹
    areaEnclosurePositiveMoment K v ≤
      ENNReal.ofReal (U + 2 * D^2 / r) * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal (2 / a) * areaEnclosurePositiveMoment P v := by
  intro a U
  have ha : 0 < a := div_pos hr (by positivity)
  refine areaEnclosure_positiveMoment_of_offDiagonal K P hD hr ha ?_ (le_max_left _ _) ?_ hLeak v
  · have hden : 0 < 2 * (1+b) := by positivity
    change b * (r / (2 * (1+b))) ≤ r / 2
    rw [← mul_div_assoc, div_le_iff₀ hden]
    linarith only [hr]
  · calc
      (1 : ℝ) = a*a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le

/-- The manuscript's norm comparison for `H+C_R` gives a positive
first moment on the same one-particle carrier. The exponential excess
is absorbed above an explicit threshold linear in `R`. -/
theorem areaEnclosure_positiveMoment_of_bandTail (K KR : Spectrum H)
    {R a D C : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hD : 0 ≤ D) (hC : 0 < C)
    (v : H.E)
    (hTail : ∀ t > (0 : ℝ), ‖KR.P (Ioi t) v‖ ≤ ‖K.P (Ioi (a*t/2)) v‖ +
      min 1 (C * Real.exp (D*R-a*t/4)) * ‖v‖) :
    let U := 4 * (D*R + max 0 (Real.log C)) / a
    areaEnclosurePositiveMoment KR v ≤
      ENNReal.ofReal (U + 4/a) * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal (4/a) * areaEnclosurePositiveMoment K v := by
  intro U
  have hU : 0 ≤ U := by unfold U; positivity
  have ha₂ : 0 < a / 2 := half_pos ha
  have h := areaEnclosure_positiveMoment_of_tail KR K (D := 1) hU ha₂ ha₂ v ?_
  · simpa only [one_pow, mul_one, div_div_eq_mul_div, show (2 : ℝ) * 2 = 4 by norm_num] using h
  · intro t ht
    have hShift : a * U / 4 = D*R + max 0 (Real.log C) := by unfold U; field_simp
    have hExp : C * Real.exp (D*R-a*t/4) ≤ Real.exp (-(a/2) * (t-U) / 2) := by
      rw [← Real.exp_log hC, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hShift, le_max_right 0 (Real.log C)]
    rw [div_mul_eq_mul_div, one_mul]
    exact (hTail t (hU.trans_lt ht)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hExp) (norm_nonneg v)) _)

/-- The two leakage bounds imply the whole one-particle estimate in
`ent-mod-band`. Its constant is independent of the band radius and the
spectral multiplicity, given uniform leakage constants. -/
theorem areaEnclosure_positiveMoment_of_leakage (K P : Spectrum H)
    {D b r a E C : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hr : 0 < r)
    (ha : 0 < a) (hE : 0 ≤ E) (hC : 0 < C)
    (hLeak : ∀ T ≥ (1 : ℝ), ∀ t ≥ (1 : ℝ),
      ‖K.P (Ioi t) * P.P (Iic T)‖ ≤ D * Real.exp (b*T-r*t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (KR : Spectrum H) (R : ℝ), 1 ≤ R → ∀ v : H.E,
      (∀ t > (0 : ℝ), ‖KR.P (Ioi t) v‖ ≤ ‖K.P (Ioi (a*t/2)) v‖ +
        min 1 (C * Real.exp (E*R-a*t/4)) * ‖v‖) →
      areaEnclosurePositiveMoment KR v ≤ ENNReal.ofReal M *
        (ENNReal.ofReal R * ENNReal.ofReal (‖v‖^2) + areaEnclosurePositiveMoment P v) := by
  let α := r / (2 * (1 + b))
  have hα : 0 < α := div_pos hr (by positivity)
  let A := max 1 α⁻¹ + 2 * D^2 / r
  let B := 2 / α
  let F := 4 / a
  let G := 4 * (E + max 0 (Real.log C) + 1) / a
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  let M := max (G + F*A) (F*B)
  have hM : 0 ≤ M := (mul_nonneg hF hB).trans (le_max_right _ _)
  refine ⟨M, hM, fun KR R hR v hTail => ?_⟩
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hK : areaEnclosurePositiveMoment K v ≤
      ENNReal.ofReal A * ENNReal.ofReal (‖v‖^2) +
        ENNReal.ofReal B * areaEnclosurePositiveMoment P v :=
    areaEnclosure_positiveMoment_of_exponentialLeakage K P hD hb hr hLeak v
  have hKR := areaEnclosure_positiveMoment_of_bandTail K KR hR₀ ha hE hC v hTail
  dsimp only at hKR
  have hU : 4 * (E*R + max 0 (Real.log C)) / a + 4/a ≤ G * R := by
    have hScale := mul_le_mul_of_nonneg_left hR
      (show 0 ≤ max 0 (Real.log C) + 1 by positivity)
    have hQuot := div_le_div_of_nonneg_right
      (show 4 * (E*R + max 0 (Real.log C) + 1) ≤
        4 * (E + max 0 (Real.log C) + 1) * R by nlinarith only [hScale]) ha.le
    unfold G
    convert hQuot using 1 <;> ring
  have hMass : G*R + F*A ≤ M*R := by
    calc
      _ ≤ (G + F*A)*R := by
        have h := mul_le_mul_of_nonneg_left hR (mul_nonneg hF hA)
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hR₀
  let N := ENNReal.ofReal (‖v‖^2)
  let p := areaEnclosurePositiveMoment P v
  calc
    _ ≤ ENNReal.ofReal (G*R) * N + ENNReal.ofReal F *
          (ENNReal.ofReal A * N + ENNReal.ofReal B * p) :=
      hKR.trans (add_le_add
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hU) N) (mul_le_mul_right hK _))
    _ = ENNReal.ofReal (G*R + F*A) * N + ENNReal.ofReal (F*B) * p := by
      rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc, ← add_mul,
        ← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul hF,
        ← ENNReal.ofReal_add (mul_nonneg hG hR₀) (mul_nonneg hF hA)]
    _ ≤ ENNReal.ofReal (M*R) * N + ENNReal.ofReal M * p :=
      add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hMass) _)
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
    _ = _ := by rw [ENNReal.ofReal_mul hM, mul_assoc, ← mul_add]

end QG.Scalar.Laboratory
