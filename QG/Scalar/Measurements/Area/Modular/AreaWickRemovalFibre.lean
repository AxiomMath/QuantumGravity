import QG.Scalar.Measurements.Area.Modular.AreaWickScaledFibre
import QG.Boson.Removal.Pair.Plane

/-! Weighted Wick fibres on the comoving momentum plane. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Fields

namespace QG.Scalar.Laboratory

private theorem areaWickFibreLog_pow {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p)
    (d : ℕ) (hd : 0 < d) :
    areaWickFibreLog (p / L)^(2*d) ≤
      (4+(d : ℝ))^d * (1 + Real.log L)^d * max 1 p⁻¹ := by
  let A := max 1 p⁻¹
  let Λ := 1 + Real.log L
  let e : ℝ := 1 / (d : ℝ)
  have hL₀ := zero_lt_one.trans_le hL
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ := zero_lt_one.trans_le hA
  have hΛ : 1 ≤ Λ := by dsimp [Λ]; linarith [Real.log_nonneg hL]
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have he : 0 < e := one_div_pos.mpr hd₀
  have hProd : 2 + 2 / (p / L) ≤ 4 * L * A := by
    rw [div_div_eq_mul_div, div_eq_mul_inv]
    have ha := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) p⁻¹) (show 0 ≤ 2*L by positivity)
    have hla : 1 ≤ L*A := one_le_mul_of_one_le_of_one_le hL hA
    change 2 * L * p⁻¹ ≤ 2 * L * A at ha
    linarith
  have hLog := Real.log_le_log (show 0 < 2 + 2 / (p / L) by positivity) hProd
  rw [Real.log_mul (by positivity : 4 * L ≠ 0) hA₀.ne', Real.log_mul (by norm_num) hL₀.ne'] at hLog
  have hFour : Real.log 4 ≤ 3 := by
    simpa only [show (4 : ℝ) - 1 = 3 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  have hAexp : 1 ≤ A^e := Real.one_le_rpow hA he.le
  have hSmall := Real.log_le_rpow_div hA₀.le he
  have hSmall' : Real.log A ≤ A^e * (d : ℝ) := by
    simpa only [e, one_div, div_inv_eq_mul] using hSmall
  have hRight : 1 ≤ (4+(d : ℝ)) * Λ * A^e :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) hΛ) hAexp
  have hBound : areaWickFibreLog (p / L)^2 ≤ (4+(d : ℝ)) * Λ * A^e := by
    unfold areaWickFibreLog
    by_cases h : Real.sqrt (Real.log (2 + 2 / (p / L))) ≤ 1
    · rw [max_eq_left h, one_pow]; exact hRight
    rw [max_eq_right (le_of_not_ge h), Real.sq_sqrt (by
      apply Real.log_nonneg
      have : 0 ≤ 2 / (p / L) := by positivity
      linarith)]
    calc
      _ ≤ 3 + Real.log L + A^e * (d : ℝ) := by linarith only [hLog, hFour, hSmall']
      _ ≤ (4+(d : ℝ)) * Λ * A^e := by
        have hLA : Λ ≤ Λ * A^e := le_mul_of_one_le_right (by linarith) hAexp
        have hAΛ : A^e ≤ Λ * A^e := le_mul_of_one_le_left (by positivity) hΛ
        have hdA := mul_le_mul_of_nonneg_left hAΛ hd₀.le
        dsimp [Λ] at *
        nlinarith only [hLA, hdA, hΛ, hAexp, mul_nonneg (sub_nonneg.mpr hΛ) (sub_nonneg.mpr hAexp)]
  have hPow := pow_le_pow_left₀ (sq_nonneg _) hBound d
  have hAe : (A^e)^d = A := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hA), show e * (d : ℝ) = 1 by
      exact div_mul_cancel₀ 1 hd₀.ne', Real.rpow_one]
  simpa only [← pow_mul, mul_pow, hAe] using hPow

private theorem areaWick_incomingWeight {p : ℝ} (hp : 0 < p) :
    max 1 p⁻¹ ≤ (1 + p^(-3/4 : ℝ))^2 := by
  rw [max_le_iff]
  refine ⟨one_le_pow₀ (le_add_of_nonneg_right (Real.rpow_nonneg hp.le _)), ?_⟩
  by_cases h : 1 ≤ p
  · exact (inv_le_one_of_one_le₀ h).trans (one_le_pow₀ (le_add_of_nonneg_right (Real.rpow_nonneg hp.le _)))
  have he : p⁻¹ ≤ p^(-3/2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hp (le_of_not_ge h) (by norm_num)
  refine he.trans ?_
  rw [show p^(-3/2 : ℝ) = (p^(-3/4 : ℝ))^2 by rw [← Real.rpow_mul_natCast hp.le]; norm_num]
  nlinarith [Real.rpow_nonneg hp.le (-3/4 : ℝ)]

private theorem areaWick_removalBudget {L p : ℝ} (hL : 1 ≤ L) (hp : 0 < p) (m : ℕ) :
    let D := areaWickFibreLog (p/L)
    let r := p/(2*D)
    let R := 2*p*D
    (((1+R)^m * (1+r^(-1/2 : ℝ)))^2)^2 * (p/L)^2 * D^8 ≤
      (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5)) *
        (1 + Real.log L)^(2*m+5) / L^2 * ((1+p)^(2*m+1) * (1+p^(-3/4 : ℝ)))^2 := by
  let D := areaWickFibreLog (p/L)
  let r := p/(2*D)
  let R := 2*p*D
  let Λ := 1 + Real.log L
  let a := r^(-1/2 : ℝ)
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; linarith [Real.log_nonneg hL]
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 1 + R ≤ 2*(1+p)*D := by dsimp only [R]; linarith
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hr.le _
  have ha : a^2 = 2*D/p := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast hr.le, show (-1/2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
    dsimp only [r]
    exact inv_div _ _
  have hs : (1+a)^2 ≤ 2*(1+a^2) := by nlinarith [sq_nonneg (1-a)]
  have hsmall : (1+a)^4 * p^2 ≤ 16*(1+p)^2*D^2 := by
    calc
      _ ≤ (2*(1+a^2))^2 * p^2 := by rw [show (4:ℕ)=2*2 by decide, pow_mul]; gcongr
      _ = 4*(p+2*D)^2 := by rw [ha]; field_simp; norm_num
      _ ≤ 4*(2*(1+p)*D)^2 := by
        have hpD : p ≤ 2*p*D := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hD)]
        gcongr
        linarith
      _ = _ := by ring
  have hlarge : ((1+R)^m)^4 ≤ (2 : ℝ)^(4*m) * (1+p)^(4*m) * D^(4*m) := by
    calc
      _ ≤ ((2*(1+p)*D)^m)^4 := by gcongr
      _ = _ := by rw [← pow_mul, mul_comm m 4, mul_pow, mul_pow]
  have hlog := areaWickFibreLog_pow hL hp (2*m+5) (by omega)
  have hlogExp : 2*(2*m+5) = 4*m+8+2 := by omega
  rw [hlogExp, pow_add D (4*m+8), pow_add D (4*m)] at hlog
  have hIn := areaWick_incomingWeight hp
  change (((1+R)^m * (1+a))^2)^2 * (p/L)^2 * D^8 ≤ _
  calc
    _ = (((1+R)^m)^4 * ((1+a)^4 * p^2) * D^8) / L^2 := by
      rw [div_pow, ← pow_mul]; norm_num; ring
    _ ≤ (((2 : ℝ)^(4*m) * (1+p)^(4*m) * D^(4*m)) * (16*(1+p)^2*D^2) * D^8) / L^2 := by
      gcongr
    _ = (16 * (2 : ℝ)^(4*m) * ((1+p)^(2*m+1))^2) * (D^(4*m)*D^8*D^2) / L^2 := by
      rw [← pow_mul, show (2*m+1)*2 = 4*m+2 by omega, pow_add]
      ring
    _ ≤ (16 * (2 : ℝ)^(4*m) * ((1+p)^(2*m+1))^2) *
        ((4+(2*m+5 : ℕ))^(2*m+5) * Λ^(2*m+5) * max 1 p⁻¹) / L^2 := by gcongr
    _ ≤ (16 * (2 : ℝ)^(4*m) * ((1+p)^(2*m+1))^2) *
        ((4+(2*m+5 : ℕ))^(2*m+5) * Λ^(2*m+5) * (1+p^(-3/4 : ℝ))^2) / L^2 := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The two original outgoing slots can both carry any fixed ordinary
moment and the inverse half-energy factors needed for normal ordering.
The squared fibre costs inverse length squared times a fixed log power. -/
theorem areaWick_scaled_removal_fibre (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ} (hMeas : ∀ a, Measurable (fun k => K k a))
    (hK : ∀ k a, ‖K k a‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    {L : ℝ} (hL : 1 ≤ L) (u : Space3) (a : Spins 3) (m : ℕ) :
    let V (v : Space3) := ‖costPlane m
      (fun v : Space3 × Space3 => rareReturn_dilatedShell L (fun k => K k a) (planeTriple (u,v.1)))
      (v, -u-v)‖^2
    Integrable V ∧
      (∫ v, V v) ≤
        (24576 * Real.pi * C^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))) *
        (1 + Real.log L)^(2*m+5) / L^2 * (labelWeight (2*m+1) u)^2 := by
  dsimp only
  have hL₀ := zero_lt_one.trans_le hL
  let J := rareReturn_dilatedShell L (fun k => K k a)
  let U (v : Space3) := ‖J (planeTriple (u,v))‖^2
  let V (v : Space3) := ‖costPlane m (fun q : Space3 × Space3 => J (planeTriple (u,q.1)))
    (v, -u-v)‖^2
  let p := ‖u‖
  let D := areaWickFibreLog (p/L)
  let r := p/(2*D)
  let R := 2*p*D
  let M := ((1+R)^m * (1+r^(-1/2 : ℝ)))^2
  have hR₀ : 0 ≤ R := by dsimp only [R, p, D, areaWickFibreLog]; positivity
  let u' := L⁻¹ • u
  have hFn : ‖u'‖ = p / L := by
    rw [show u' = L⁻¹ • u from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le),
      div_eq_mul_inv, mul_comm]
  have hprod (v : Space3) :
      (fun i => L⁻¹ • planeTriple (u,v) i) = planeTriple (u', L⁻¹ • v) := by
    funext i
    fin_cases i <;> simp [planeTriple, u', smul_sub, smul_neg]
  have hScale (v : Space3) (i : Fin 3) :
      ‖planeTriple (u,v) i‖ = L * ‖planeTriple (u', L⁻¹ • v) i‖ := by
    rw [← hprod, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le),
      mul_inv_cancel_left₀ hL₀.ne']
  obtain ⟨hInt,hNorm⟩ := areaWick_halfEnergy_fibre_bound cut hC hMeas hK hZero u' a 0
    (L := 0) le_rfl
  simp only [zero_mul, add_zero, one_mul] at hInt hNorm
  let F (v : Space3) := ‖K (planeTriple (u',v)) a‖^2
  have hPow : (L ^ (-3/2 : ℝ))^2 = (L^3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num [Real.rpow_neg hL₀.le, Real.rpow_natCast]
  have hEq : U = fun v => (L^3)⁻¹ * F (L⁻¹ • v) := by
    funext v
    unfold U J rareReturn_dilatedShell F
    rw [hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),
      mul_pow, hPow]
  have hU : Integrable U := by
    rw [hEq]
    exact (hInt.comp_smul (inv_ne_zero hL₀.ne')).const_mul _
  have hUNorm : ∫ v, U v ≤ 24576 * Real.pi * C^2 * (p/L)^2 * D^8 := by
    rw [hEq, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F hL₀.le,
      finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    change (∫ v, F v) ≤ _
    rwa [hFn] at hNorm
  have hDom (v : Space3) : V v ≤ M^2 * U v := by
    let k := planeTriple (u', L⁻¹ • v)
    by_cases hk : K k a = 0
    · have hJ : J (planeTriple (u,v)) = 0 := by unfold J rareReturn_dilatedShell; rw [hprod]; simp [k, hk]
      simp [V, costPlane, U, hJ]
    have hcut := fun hz => hk (hZero k a hz)
    have hBounds (i : Fin 3) : r ≤ ‖planeTriple (u,v) i‖ ∧ ‖planeTriple (u,v) i‖ ≤ R := by
      have ⟨_,hl,hu⟩ := areaWick_fibre_shell cut k hcut 0 i
      change ‖u'‖ / (2 * areaWickFibreLog ‖u'‖) ≤ ‖k i‖ at hl
      change ‖k i‖ ≤ 2 * ‖u'‖ * areaWickFibreLog ‖u'‖ at hu
      rw [hFn] at hl hu
      rw [hScale]
      change r ≤ L * ‖k i‖ ∧ L * ‖k i‖ ≤ R
      have e₁ : L * ((p / L) / (2 * D)) = r := by dsimp only [r]; field_simp
      have e₂ : L * (2 * (p / L) * D) = R := by dsimp only [R]; field_simp
      exact ⟨e₁ ▸ mul_le_mul_of_nonneg_left hl hL₀.le, e₂ ▸ mul_le_mul_of_nonneg_left hu hL₀.le⟩
    have hp : 0 < p := by
      have hh := (areaWick_fibre_shell cut k hcut 0 0).1
      change 0 < ‖u'‖ at hh
      rwa [hFn, div_pos_iff_of_pos_right hL₀] at hh
    have hr : 0 < r := by dsimp only [r, D, areaWickFibreLog]; positivity
    have hw (k : Space3) (hl : r ≤ ‖k‖) (hu : ‖k‖ ≤ R) :
        (1+‖k‖)^m * removalWeight k ≤ (1+R)^m * (1+r^(-1/2 : ℝ)) := by
      unfold removalWeight
      have hinv := Real.rpow_le_rpow_of_nonpos hr hl (by norm_num : (-1/2 : ℝ) ≤ 0)
      exact mul_le_mul (by gcongr) (by linarith only [hinv]) (by positivity) (by positivity)
    have hw₁ := hw v (hBounds 1).1 (hBounds 1).2
    have hw₂ := hw (-u-v) (hBounds 2).1 (hBounds 2).2
    have hNonneg (k : Space3) : 0 ≤ (1+‖k‖)^m * removalWeight k :=
      mul_nonneg (by positivity) (removalWeight_nonneg k)
    simp only [V, costPlane, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _),
      abs_of_nonneg (removalWeight_nonneg _)]
    change _ ≤ M^2 * ‖J (planeTriple (u,v))‖^2
    rw [← mul_pow]
    apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (hNonneg _)) (hNonneg _)) _ 2
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hw₁ hw₂ (hNonneg _) (by positivity))
      (norm_nonneg _)).trans_eq ?_
    dsimp only [M]
    ring
  have hPlane : Measurable (fun v : Space3 => planeTriple (u,v)) := by
    apply measurable_pi_iff.mpr
    intro j
    fin_cases j <;> dsimp [planeTriple] <;> fun_prop
  have hWeight : Measurable (fun k : Space3 => (1+‖k‖)^m * removalWeight k) := by
    apply Measurable.mul ((measurable_const.add measurable_norm).pow_const m)
    exact measurable_const.add (measurable_norm.pow_const _)
  have hV : Measurable V := by
    unfold V costPlane
    exact (((rareReturn_dilatedShell_measurable L (hMeas a)).comp hPlane).mul
      hWeight.complex_ofReal |>.mul (hWeight.complex_ofReal.comp (measurable_const.sub measurable_id))).norm.pow_const 2
  have hVi : Integrable V := by
    refine (hU.const_mul (M^2)).mono' hV.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (by dsimp only [V]; positivity)]
    exact hDom v
  refine ⟨hVi, ?_⟩
  change (∫ v, V v) ≤ _
  have hLe := integral_mono hVi (hU.const_mul (M^2)) hDom
  rw [integral_const_mul] at hLe
  refine hLe.trans ((mul_le_mul_of_nonneg_left hUNorm (sq_nonneg M)).trans ?_)
  by_cases hp : 0 < p
  · convert mul_le_mul_of_nonneg_left (areaWick_removalBudget hL hp m)
      (show 0 ≤ 24576 * Real.pi * C^2 by positivity [Real.pi_pos]) using 1
    · dsimp only [M, D, r, R]; ring
    · dsimp only [labelWeight, p]; ring
  · have hp₀ : p = 0 := le_antisymm (not_lt.mp hp) (norm_nonneg _)
    rw [hp₀]
    simp only [zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    positivity [Real.pi_pos, Real.log_nonneg hL]

end QG.Scalar.Laboratory
