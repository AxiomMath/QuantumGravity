import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre
import QG.Scalar.Fields.Returns.Closing.RareReturnWickComoving

/-! Momentum-fibre control without a lower cutoff on the contracted leg. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel Boson Removal
open private freeRatio freeRatio_pos signedFree_cutoff_compare from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre
open private ballMajorant ballMajorant_mem ballMajorant_sq ratio_bound
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

set_option autoImplicit false

private theorem native_fibre_ratio_power (n : ℕ) (hn : 0 < n) {e : ℝ} (he : 0 < e) :
    ∃ C > (0 : ℝ), ∀ {L t : ℝ}, 1 ≤ L → 0 < t →
      (max 1 (freeRatio (t/L)))^n ≤ C * L^e * (max 1 t⁻¹)^e := by
  let a := 2 * e / n
  have ha : 0 < a := by dsimp only [a]; positivity
  let C := max 1 (2 * Real.sqrt (4^a / a))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C^n, pow_pos (zero_lt_one.trans_le hC) _, ?_⟩
  intro L t hL ht
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let D := max (1 : ℝ) t⁻¹
  have hD : 1 ≤ D := le_max_left _ _
  have hDp : 0 < D := zero_lt_one.trans_le hD
  let P := L * D
  have hP : 1 ≤ P := by dsimp only [P]; exact one_le_mul_of_one_le_of_one_le hL hD
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hIn : 0 ≤ 2 + 2/(t/L) := by positivity
  have hIn' : 2 + 2/(t/L) ≤ 4*P := by
    rw [show 2/(t/L) = (2*L)*t⁻¹ by rw [div_div_eq_mul_div, div_eq_mul_inv]]
    have hh := mul_le_mul_of_nonneg_left (show t⁻¹ ≤ D from le_max_right _ _) (by positivity : 0 ≤ 2*L)
    change _ ≤ _ at hh
    rw [mul_assoc (2 : ℝ) L D] at hh
    change 2 * L * t⁻¹ ≤ 2 * P at hh
    linarith
  have hLog : Real.log (2 + 2/(t/L)) ≤ (4^a / a) * P^a := by
    calc
      _ ≤ (2 + 2/(t/L))^a / a := Real.log_le_rpow_div hIn ha
      _ ≤ (4*P)^a / a := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hIn hIn' ha.le) ha.le
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hPp.le]; ring
  have hRoot : freeRatio (t/L) ≤ (2 * Real.sqrt (4^a / a)) * P^(a/2) := by
    have h := Real.sqrt_le_sqrt hLog
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4^a / a), Real.sqrt_eq_rpow (P^a),
      ← Real.rpow_mul hPp.le] at h
    simpa only [freeRatio, mul_assoc, div_eq_mul_inv, one_mul, one_div] using
      mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have hM : max 1 (freeRatio (t/L)) ≤ C * P^(a/2) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hP (by positivity))
    · exact hRoot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have heq : a / 2 * (n : ℝ) = e := by
    dsimp only [a]
    field_simp
  calc
    _ ≤ (C * P^(a/2))^n := pow_le_pow_left₀ (by positivity) hM _
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hPp.le, heq, Real.mul_rpow hLp.le hDp.le, ← mul_assoc]

private theorem native_fibre_soft_weight {t e : ℝ} (ht : 0 < t)
    (he' : e ≤ 1/4) :
    t * (1 + t^(-3/4 : ℝ))^2 * (max 1 t⁻¹)^e ≤ 2 * (1+t) * (1+t^(-3/4 : ℝ)) := by
  let W := 1 + t^(-3/4 : ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  change t * W^2 * (max 1 t⁻¹)^e ≤ 2 * (1+t) * W
  have h : t * W * (max 1 t⁻¹)^e ≤ 2 * (1+t) := by
    by_cases hs : 1 ≤ t
    · rw [max_eq_left (inv_le_one_of_one_le₀ hs), Real.one_rpow, mul_one]
      have hWt : W ≤ 2 := by
        dsimp only [W]
        linarith [Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num : (-3/4 : ℝ) ≤ 0)]
      calc
        _ ≤ t * 2 := mul_le_mul_of_nonneg_left hWt ht.le
        _ ≤ _ := by linarith
    · have hs' : t ≤ 1 := le_of_not_ge hs
      rw [max_eq_right ((one_le_inv₀ ht).mpr hs'), Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
      have hWt : W ≤ 2 * t^(-3/4 : ℝ) := by
        dsimp only [W]
        linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht hs' (by norm_num : (-3/4 : ℝ) ≤ 0)]
      calc
        _ ≤ t * (2 * t^(-3/4 : ℝ)) * t^(-e) := by gcongr
        _ = 2 * t^(1/4-e) := by
          rw [show t * (2 * t^(-3/4 : ℝ)) * t^(-e) = 2 * ((t * t^(-3/4 : ℝ)) * t^(-e)) by ring]
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht, ← Real.rpow_add ht]
          congr 2
          ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one ht.le hs' (by linarith)) (by norm_num)
        _ ≤ _ := by linarith
  calc
    _ = (t * W * (max 1 t⁻¹)^e) * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hW

private theorem native_fibre_weight_at (m : ℕ) {t H : ℝ} (ht : 0 < t)
    (hH : 1 ≤ H) {k : Space3} (hl : t/H ≤ ‖k‖) (hu : ‖k‖ ≤ t*H) :
    labelWeight m k ≤ H^(m+1) * (1+t)^m * (1+t^(-3/4 : ℝ)) := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hTop : (1 + ‖k‖)^m ≤ (H * (1+t))^m := by
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_add, mul_one]
    linarith [mul_comm H t]
  have hBot : 1 + ‖k‖^(-3/4 : ℝ) ≤ H * (1+t^(-3/4 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (div_pos ht hHp) hl (by norm_num : (-3/4 : ℝ) ≤ 0)
    rw [Real.div_rpow ht.le hHp.le] at h
    change _ ≤ t^(-3/4 : ℝ) / H^(-3/4 : ℝ) at h
    have hi : (H^(-3/4 : ℝ))⁻¹ = H^(3/4 : ℝ) := by rw [← Real.rpow_neg hHp.le]; congr 1; ring
    have hm : ‖k‖^(-3/4 : ℝ) ≤ t^(-3/4 : ℝ) * (H^(-3/4 : ℝ))⁻¹ := h
    rw [hi] at hm
    have hh : H ^ (3/4 : ℝ) ≤ H := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (3/4 : ℝ) ≤ 1)
    have hb := hm.trans (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht.le _))
    rw [mul_add, mul_one, mul_comm H _]
    linarith
  unfold labelWeight
  calc
    _ ≤ (H * (1+t))^m * (H * (1+t^(-3/4 : ℝ))) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- The symmetrized physical cubic, measured after the exact unitary
pullback, has an integrable weighted fibre through every contracted momentum.
The constant is uniform over its physical shears and over L ≥ 1. -/
theorem calibrationComoving_weightedFibre (c : Constants) (m : ℕ) {e : ℝ}
    (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) {K : Shell 3 → ℂ} {J : ℝ}, 0 ≤ J →
      Measurable K →
      (∀ k, ‖K k‖ ≤ J * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)) →
      (∀ k, A.cut.weight k = 0 → K k = 0) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ x : Space3,
        let F (y : Space3) := rareReturn_dilatedShell L K (planeTriple (x,y)) *
          (labelWeight m y : ℂ) * (labelWeight m (-x-y) : ℂ)
        MemLp F 2 volume ∧
          (∫ y, ‖F y‖^2) ≤
            (C * J * L⁻¹ * L^e * labelWeight (2*m+1) x)^2 := by
  obtain ⟨D, hD, hPow⟩ := native_fibre_ratio_power (2*m+6) (by omega) he
  let V := 4 * Real.pi / 3
  have hV : 0 < V := by dsimp only [V]; positivity [Real.pi_pos]
  refine ⟨6 * Real.sqrt V * D, by positivity, ?_⟩
  intro A K J hJ hK hRatio hZero L hL x F
  have hLp := zero_lt_one.trans_le hL
  let t := ‖x‖
  let H := max 1 (freeRatio (t/L))
  have hH : 1 ≤ H := le_max_left _ _
  have hHp := zero_lt_one.trans_le hH
  have hFm : Measurable F := by
    have hPlane : Measurable (fun y : Space3 => planeTriple (x,y)) := by
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i <;> simp only [planeTriple] <;> fun_prop
    exact (((rareReturn_dilatedShell_measurable L hK).comp hPlane).mul
      (Complex.continuous_ofReal.measurable.comp (LabelBounds.measurable_labelWeight m))).mul
      (Complex.continuous_ofReal.measurable.comp ((LabelBounds.measurable_labelWeight m).comp (by fun_prop)))
  have hCoeff : 0 ≤ 6 * Real.sqrt V * D * J * L⁻¹ * L^e *
      labelWeight (2*m+1) x := by
    have hW : 0 ≤ labelWeight (2*m+1) x := by unfold labelWeight; positivity
    positivity
  by_cases hx : x = 0
  · have hF : F = 0 := by
      funext y
      let q (j : Fin 3) := L⁻¹ • planeTriple (x,y) j
      have hz : A.cut.weight q = 0 := by
        by_contra h
        exact (weight_small A.cut q h).2 0 (by simp [q, planeTriple, hx])
      simp [F, rareReturn_dilatedShell, q, hZero q hz]
    rw [hF]
    simp only [Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    exact ⟨MemLp.zero, sq_nonneg _⟩
  have ht : 0 < t := norm_pos_iff.mpr hx
  let r := t/H
  let R := t*H
  let Q := 3*J*R/(L * Real.sqrt (r^3))
  let W := H^(m+1) * (1+t)^m * (1+t^(-3/4 : ℝ))
  let M := ballMajorant (Q * W^2) R
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hDom (y : Space3) : ‖F y‖ ≤ M y := by
    let k := planeTriple (x,y)
    let q (j : Fin 3) := L⁻¹ • k j
    by_cases hz : K q = 0
    · have hf : F y = 0 := by simp [F, rareReturn_dilatedShell, q, k, hz]
      rw [hf, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hc : A.cut.weight q ≠ 0 := fun h => hz (hZero q h)
    have hNorm (j : Fin 3) : ‖q j‖ = ‖k j‖ / L := by
      rw [show q j = L⁻¹ • k j from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLp.le),
        div_eq_mul_inv, mul_comm]
    have hs (j : Fin 3) : r ≤ ‖k j‖ ∧ ‖k j‖ < R := by
      have h := signedFree_cutoff_compare A.cut q hc 0 j
      rw [hNorm 0, hNorm j] at h
      change (t/L) / freeRatio (t/L) < ‖k j‖/L ∧ ‖k j‖/L < (t/L)*freeRatio (t/L) at h
      have hF : 0 < freeRatio (t/L) := freeRatio_pos (div_pos ht hLp)
      have h₁ : (t/L)/H ≤ ‖k j‖/L :=
        (div_le_div_of_nonneg_left (div_nonneg ht.le hLp.le) hF (le_max_right _ _)).trans h.1.le
      have h₂ : ‖k j‖/L < (t/L)*H :=
        h.2.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg ht.le hLp.le))
      exact ⟨(div_le_div_iff_of_pos_right hLp).mp (by convert h₁ using 1; dsimp only [r]; ring),
        (div_lt_div_iff_of_pos_right hLp).mp (by convert h₂ using 1; dsimp only [R]; ring)⟩
    have hqb (j : Fin 3) : r/L ≤ ‖q j‖ ∧ ‖q j‖ ≤ R/L := by
      rw [hNorm]
      exact ⟨div_le_div_of_nonneg_right (hs j).1 hLp.le,
        div_le_div_of_nonneg_right (hs j).2.le hLp.le⟩
    have hPower : Real.sqrt (L^3) = L^(3/2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
      norm_num
    have hK₁ : ‖rareReturn_dilatedShell L K k‖ ≤ Q := by
      change ‖(L^(-3/2 : ℝ) : ℝ) * K q‖ ≤ Q
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hLp.le _)]
      refine (mul_le_mul_of_nonneg_left
        ((hRatio q).trans (ratio_bound (div_pos hr hLp) hJ q hqb))
        (Real.rpow_nonneg hLp.le _)).trans_eq ?_
      rw [show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hLp.le, div_pow,
        Real.sqrt_div (by positivity), hPower]
      dsimp only [Q]
      field_simp [hLp.ne', (Real.rpow_pos_of_pos hLp (3/2 : ℝ)).ne',
        (Real.sqrt_pos.2 (pow_pos hr 3)).ne']
    have hy : y ∈ Metric.ball (0 : Space3) R := mem_ball_zero_iff.mpr (hs 1).2
    have h₁ : labelWeight m y ≤ W := native_fibre_weight_at m ht hH (hs 1).1 (hs 1).2.le
    have h₂ : labelWeight m (-x-y) ≤ W := native_fibre_weight_at m ht hH (hs 2).1 (hs 2).2.le
    have hn (z : Space3) : 0 ≤ labelWeight m z := by unfold labelWeight; positivity
    rw [show M y = Q * W^2 from Set.indicator_of_mem hy _]
    change ‖rareReturn_dilatedShell L K k * (labelWeight m y : ℂ) *
      (labelWeight m (-x-y) : ℂ)‖ ≤ _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _)]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hK₁ h₁ (hn _) hQ) h₂ (hn _) (mul_nonneg hQ hW)
  have hMem : MemLp F 2 volume := (ballMajorant_mem _ _).mono hFm.aestronglyMeasurable
    (ae_of_all _ fun y => (hDom y).trans (le_abs_self _))
  refine ⟨hMem, ?_⟩
  have hi := integral_mono (hMem.integrable_norm_pow (by decide))
    ((memLp_two_iff_integrable_sq
      (ballMajorant_mem (Q*W^2) R).aestronglyMeasurable).mp (ballMajorant_mem (Q*W^2) R))
    (fun y => pow_le_pow_left₀ (norm_nonneg _) (hDom y) 2)
  let Z := H^(2*m+6) * t * (1+t)^(2*m) * (1+t^(-3/4 : ℝ))^2
  have hBoundZ : Z ≤ (2*D) * L^e * labelWeight (2*m+1) x := by
    have hp := hPow hL ht
    have hs := native_fibre_soft_weight ht he'
    change Z ≤ 2*D*L^e*((1+t)^(2*m+1)*(1+t^(-3/4 : ℝ)))
    rw [pow_succ]
    calc
      _ ≤ (D * L^e * (max 1 t⁻¹)^e) * t * (1+t)^(2*m) * (1+t^(-3/4 : ℝ))^2 := by
        dsimp only [Z]
        gcongr
      _ = (D*L^e*(1+t)^(2*m)) * (t*(1+t^(-3/4 : ℝ))^2*(max 1 t⁻¹)^e) := by ring
      _ ≤ (D*L^e*(1+t)^(2*m)) * (2*(1+t)*(1+t^(-3/4 : ℝ))) := by gcongr
      _ = _ := by change _ = (2*D)*L^e*((1+t)^(2*m)*(1+t)*(1+t^(-3/4 : ℝ))); ring
  refine hi.trans ?_
  rw [show (∫ y, M y ^ 2) = (Q*W^2)^2*(V*R^3) from ballMajorant_sq _ hR.le]
  have hIdent : (Q*W^2)^2*(V*R^3) = (3*Real.sqrt V*J*L⁻¹*Z)^2 := by
    have hh : (H^(m+1))^2 * H^4 = H^(2*m+6) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hf : ((1+t)^m)^2 = (1+t)^(2*m) := by rw [← pow_mul, mul_comm m 2]
    dsimp only [Q, W, Z, r, R]
    rw [← hh, ← hf]
    simp only [mul_pow, div_pow, Real.sq_sqrt hV.le,
      Real.sq_sqrt (div_nonneg (pow_nonneg ht.le 3) (pow_nonneg hHp.le 3))]
    field_simp [hLp.ne', ht.ne', hHp.ne']
  rw [hIdent]
  apply pow_le_pow_left₀ (by dsimp only [Z]; positivity) _ 2
  exact (mul_le_mul_of_nonneg_left hBoundZ (by positivity : 0 ≤ 3*Real.sqrt V*J*L⁻¹)).trans_eq (by ring)

private theorem calibration_firstLeg_of_fibre {W : Space3 → ℝ} (hW : ∀ x, 0 ≤ W x)
    {K : Shell 3 → ℂ} (hK : Measurable K)
    {g : Amp} (hg : Amplitude g)
    (hgW : Amplitude (weightAmp W g)) (a : Component)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x, MemLp (fun y => K (planeTriple (x,y))) 2 volume ∧
      (∫ y, ‖K (planeTriple (x,y))‖^2) ≤ C * (W x)^2) :
    MemLp (firstLeg a K g) 2 volume ∧
      (∫ p, ‖firstLeg a K g p‖^2) ≤ C * normAmp (weightAmp W g)^2 := by
  let M (p : Space3 × Space3) := ‖K (planeTriple p)‖^2 * ‖g p.1 a‖^2
  let G (x : Space3) := C * ‖weightAmp W g x a‖^2
  have hV : Measurable (planeTriple : Space3 × Space3 → Shell 3) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp only [planeTriple] <;> fun_prop
  have hM : AEStronglyMeasurable M volume :=
    (((hK.comp hV).norm.pow_const 2).aestronglyMeasurable).mul
      ((hg.1 a).aestronglyMeasurable.norm.pow 2).comp_fst
  have hG : Integrable G volume := ((hgW.1 a).integrable_norm_pow (by decide)).const_mul _
  have hM0 (p : Space3 × Space3) : 0 ≤ M p := by dsimp [M]; positivity
  have hMi (x : Space3) : Integrable (fun y => M (x,y)) volume := by
    change Integrable (fun y => ‖K (planeTriple (x,y))‖^2 * ‖g x a‖^2) volume
    exact ((hBound x).1.integrable_norm_pow (by decide)).mul_const _
  have hLe (x : Space3) : (∫ y, M (x,y)) ≤ G x := by
    change (∫ y, ‖K (planeTriple (x,y))‖^2 * ‖g x a‖^2) ≤ _
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hBound x).2 (sq_nonneg _)).trans_eq ?_
    dsimp only [G, weightAmp, Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW x),
      mul_pow, mul_assoc]
  have hInt : Integrable M volume := by
    apply (integrable_prod_iff hM).mpr
    refine ⟨ae_of_all _ hMi, hG.mono' hM.norm.integral_prod_right' (ae_of_all _ fun x => ?_)⟩
    rw [show (∫ y, ‖M (x, y)‖) = ∫ y, M (x,y) from
      integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (hM0 (x,y))),
      Real.norm_of_nonneg (integral_nonneg fun y => hM0 (x,y))]
    exact hLe x
  let T (p : Space3 × Space3) := (-p.1-p.2,p.1)
  have hT : MeasurePreserving T volume volume := plane_pair 2 0 (by decide)
  have hEq (p : Space3 × Space3) : ‖firstLeg a K g p‖^2 = M (T p) := by
    simp only [firstLeg, M, T, norm_mul, mul_pow]
  have hMem : MemLp (firstLeg a K g) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (firstLeg_meas a hK hg)]
    exact (hT.integrable_comp_of_integrable hInt).congr (ae_of_all _ fun p => (hEq p).symm)
  refine ⟨hMem, ?_⟩
  simp_rw [hEq]
  rw [plane_integral_comp hT hM]
  have hG' : (∫ p, M p) ≤ ∫ x, G x := by
    change (∫ p, M p ∂(volume : Measure Space3).prod volume) ≤ _
    rw [integral_prod _ hInt]
    exact integral_mono hInt.integral_prod_left hG hLe
  refine hG'.trans ?_
  rw [show (∫ x, G x) = C * ∫ x, ‖weightAmp W g x a‖^2 from
    integral_const_mul _ _]
  exact mul_le_mul_of_nonneg_left (component_sq_le a hgW) hC


/-- Weighted kernels of the exact pulled-back quadratic on Fourier
Lebesgue measure; the location of the coherent contracted leg is retained. -/
theorem calibrationComoving_weightedPlanes {c : Constants} (A : Shear c) (m : ℕ)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (d : realFrameSpace),
      let a := dilate L⁻¹ (frameRep d)
      Amplitude (weightAmp (labelWeight (2*m+1)) a) →
      let P := (A.form d).quadraticPart.pullback (dilationFrame (zero_lt_one.trans_le hL))
      ∃ F : Spins 3 → MomentumPair → ℂ,
        (∀ u v : realFrameSpace, P.B u v = 3 * ∑ i : Spins 3, (∫ p,
          F i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
        ∀ i, let W (p : MomentumPair) :=
               F i p * (labelWeight m p.1 : ℂ) * (labelWeight m p.2 : ℂ)
             MemLp W 2 volume ∧
               (∫ p, ‖W p‖^2) ≤
                 (C * L⁻¹ * L^e * normAmp (weightAmp (labelWeight (2*m+1)) a))^2 := by
  obtain ⟨J, K, hJ, hKm, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  obtain ⟨C, hC, hFib⟩ := calibrationComoving_weightedFibre c m he he'
  refine ⟨C*J, mul_pos hC hJ, ?_⟩
  intro L hL d a haW P
  have hLp := zero_lt_one.trans_le hL
  have ha : Amplitude a := dilate_valid (inv_pos.mpr hLp) (frameRep_real d).1
  let K₀ (i : Spins 3) := rareReturn_dilatedShell L (fun k => K k i)
  let K₁ (i : Spins 3) (k : Shell 3) :=
    K₀ i k * (labelWeight m (k 1) : ℂ) * (labelWeight m (k 2) : ℂ)
  let F (i : Spins 3) := firstLeg (i 0) (K₀ i) a
  have hKm' (i : Spins 3) : Measurable (K₁ i) :=
    (((rareReturn_dilatedShell_measurable L (hKm i)).mul
      (Complex.continuous_ofReal.measurable.comp ((LabelBounds.measurable_labelWeight m).comp
        (measurable_pi_apply 1)))).mul
      (Complex.continuous_ofReal.measurable.comp ((LabelBounds.measurable_labelWeight m).comp
        (measurable_pi_apply 2))))
  refine ⟨F, ?_, fun i => ?_⟩
  · intro u v
    change (A.form d).B (dilationFrame hLp u) (dilationFrame hLp v) = _
    rw [A.form_B, hEval, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg Complex.re
      (rareReturn_dilated_pair_symbol hLp (fun k => K k i) (i 0) (i 1) (i 2) (frameRep d) u v)
  · let D := C*J*L⁻¹*L^e
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hW (x : Space3) : 0 ≤ labelWeight (2*m+1) x := by unfold labelWeight; positivity
    have hBnd (x : Space3) : MemLp (fun y => K₁ i (planeTriple (x,y))) 2 volume ∧
        (∫ y, ‖K₁ i (planeTriple (x,y))‖^2) ≤ D^2 * labelWeight (2*m+1) x ^ 2 := by
      have h := hFib A hJ.le (hKm i) (fun k => hRatio k i) (fun k => hZero k i) hL x
      exact ⟨h.1, h.2.trans_eq (by dsimp only [D]; rw [mul_pow])⟩
    obtain ⟨hMem, hNorm⟩ := calibration_firstLeg_of_fibre hW (hKm' i) ha haW (i 0) (sq_nonneg D) hBnd
    dsimp only
    have hEq : firstLeg (i 0) (K₁ i) a = fun p : MomentumPair =>
        F i p * (labelWeight m p.1 : ℂ) * (labelWeight m p.2 : ℂ) := by
      funext p
      have hk : planeTriple (-p.1 - p.2, p.1) 2 = p.2 := by
        change -(-p.1 - p.2) - p.1 = p.2
        abel
      have hk' : planeTriple (-p.1 - p.2, p.1) 1 = p.1 := rfl
      simp only [F, K₁, firstLeg, hk, hk']
      ring
    rw [hEq] at hMem hNorm
    exact ⟨hMem, hNorm.trans_eq (by dsimp only [D]; rw [← mul_pow])⟩

end QG.Scalar.Geometry
