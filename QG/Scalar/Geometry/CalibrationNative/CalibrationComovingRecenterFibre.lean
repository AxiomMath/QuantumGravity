import QG.Scalar.Geometry.CalibrationNative.CalibrationComovingFibre

/-! Momentum-fibre control without a lower cutoff on the contracted leg. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Geometry

open QG.Scalar.Fields

open ScalarModel Boson Removal
open private freeRatio freeRatio_pos signedFree_cutoff_compare from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeFibre
open private ballMajorant ballMajorant_mem ballMajorant_sq ratio_bound
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

open private native_fibre_ratio_power native_fibre_soft_weight native_fibre_weight_at
  calibration_firstLeg_of_fibre from QG.Scalar.Geometry.CalibrationNative.CalibrationComovingFibre

set_option autoImplicit false

private theorem native_fibre_soft_weight_one {t e : ℝ} (ht : 0 < t) (he : e ≤ 1/4) :
    t * (1 + t^(-3/4 : ℝ)) * (max 1 t⁻¹)^e ≤ 2 * (1+t) := by
  have h := native_fibre_soft_weight ht he
  have hW : 0 < 1 + t^(-3/4 : ℝ) := by positivity
  apply (mul_le_mul_iff_left₀ hW).mp
  simpa only [← show (t * (1 + t^(-3/4 : ℝ)) * (max 1 t⁻¹)^e) * (1 + t^(-3/4 : ℝ)) =
    t * (1 + t^(-3/4 : ℝ))^2 * (max 1 t⁻¹)^e by ring] using h


/-- The exact pulled-back cubic fibre with a label weight on the first
free leg uses only a polynomial weight on the contracted leg. -/
theorem calibrationComoving_oneWeightedFibre (c : Constants) (m : ℕ) {e : ℝ}
    (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) {K : Shell 3 → ℂ} {J : ℝ}, 0 ≤ J →
      Measurable K →
      (∀ k, ‖K k‖ ≤ J * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖)) →
      (∀ k, A.cut.weight k = 0 → K k = 0) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ x : Space3,
        let F (y : Space3) := rareReturn_dilatedShell L K (planeTriple (x,y)) *
          (labelWeight m y : ℂ)
        MemLp F 2 volume ∧
          (∫ y, ‖F y‖^2) ≤
            (C * J * L⁻¹ * L^e * (1 + ‖x‖)^(m+1))^2 := by
  obtain ⟨D, hD, hPow⟩ := native_fibre_ratio_power (m+5) (by omega) he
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
    exact ((rareReturn_dilatedShell_measurable L hK).comp hPlane).mul
      (Complex.continuous_ofReal.measurable.comp (LabelBounds.measurable_labelWeight m))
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
  let M := ballMajorant (Q * W) R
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
    have hn (z : Space3) : 0 ≤ labelWeight m z := by unfold labelWeight; positivity
    rw [show M y = Q * W from Set.indicator_of_mem hy _]
    change ‖rareReturn_dilatedShell L K k * (labelWeight m y : ℂ)‖ ≤ _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _)]
    exact mul_le_mul hK₁ h₁ (hn _) hQ
  have hMem : MemLp F 2 volume := (ballMajorant_mem _ _).mono hFm.aestronglyMeasurable
    (ae_of_all _ fun y => (hDom y).trans (le_abs_self _))
  refine ⟨hMem, ?_⟩
  have hi := integral_mono (hMem.integrable_norm_pow (by decide))
    ((memLp_two_iff_integrable_sq
      (ballMajorant_mem (Q*W) R).aestronglyMeasurable).mp (ballMajorant_mem (Q*W) R))
    (fun y => pow_le_pow_left₀ (norm_nonneg _) (hDom y) 2)
  let Z := H^(m+5) * t * (1+t)^m * (1+t^(-3/4 : ℝ))
  have hBoundZ : Z ≤ (2*D) * L^e * (1 + ‖x‖)^(m+1) := by
    have hp := hPow hL ht
    have hs := native_fibre_soft_weight_one ht he'
    change Z ≤ 2*D*L^e*(1+t)^(m+1)
    rw [pow_succ]
    calc
      _ ≤ (D * L^e * (max 1 t⁻¹)^e) * t * (1+t)^m * (1+t^(-3/4 : ℝ)) := by
        dsimp only [Z]
        gcongr
      _ = (D*L^e*(1+t)^m) * (t*(1+t^(-3/4 : ℝ))*(max 1 t⁻¹)^e) := by ring
      _ ≤ (D*L^e*(1+t)^m) * (2*(1+t)) := by gcongr
      _ = _ := by ring
  refine hi.trans ?_
  rw [show (∫ y, M y ^ 2) = (Q*W)^2*(V*R^3) from ballMajorant_sq _ hR.le]
  have hIdent : (Q*W)^2*(V*R^3) = (3*Real.sqrt V*J*L⁻¹*Z)^2 := by
    have hh : H^(m+1) * H^4 = H^(m+5) := by rw [← pow_add]
    dsimp only [Q, W, Z, r, R]
    rw [← hh]
    simp only [mul_pow, div_pow, Real.sq_sqrt hV.le,
      Real.sq_sqrt (div_nonneg (pow_nonneg ht.le 3) (pow_nonneg hHp.le 3))]
    field_simp [hLp.ne', ht.ne', hHp.ne']
  rw [hIdent]
  apply pow_le_pow_left₀ (by dsimp only [Z]; positivity) _ 2
  exact (mul_le_mul_of_nonneg_left hBoundZ (by positivity : 0 ≤ 3*Real.sqrt V*J*L⁻¹)).trans_eq (by ring)

/-- A quadratic pairing with only its first free leg weighted needs
no infrared weight on the contracted leg. -/
theorem calibrationComoving_oneWeightedPlanes {c : Constants} (A : Shear c) (m : ℕ)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (d : realFrameSpace),
      let a := dilate L⁻¹ (frameRep d)
      Amplitude (weightAmp ((fun k => (1+‖k‖)^(m+1))) a) →
      let P := (A.form d).quadraticPart.pullback (dilationFrame (zero_lt_one.trans_le hL))
      ∃ F : Spins 3 → MomentumPair → ℂ,
        (∀ u v : realFrameSpace, P.B u v = 3 * ∑ i : Spins 3, (∫ p,
          F i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
        ∀ i, let W (p : MomentumPair) :=
               F i p * (labelWeight m p.1 : ℂ)
             MemLp W 2 volume ∧
               (∫ p, ‖W p‖^2) ≤
                 (C * L⁻¹ * L^e * normAmp (weightAmp ((fun k => (1+‖k‖)^(m+1))) a))^2 := by
  obtain ⟨J, K, hJ, hKm, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  obtain ⟨C, hC, hFib⟩ := calibrationComoving_oneWeightedFibre c m he he'
  refine ⟨C*J, mul_pos hC hJ, ?_⟩
  intro L hL d a haW P
  have hLp := zero_lt_one.trans_le hL
  have ha : Amplitude a := dilate_valid (inv_pos.mpr hLp) (frameRep_real d).1
  let K₀ (i : Spins 3) := rareReturn_dilatedShell L (fun k => K k i)
  let K₁ (i : Spins 3) (k : Shell 3) :=
    K₀ i k * (labelWeight m (k 1) : ℂ)
  let F (i : Spins 3) := firstLeg (i 0) (K₀ i) a
  have hKm' (i : Spins 3) : Measurable (K₁ i) :=
    (rareReturn_dilatedShell_measurable L (hKm i)).mul
      (Complex.continuous_ofReal.measurable.comp ((LabelBounds.measurable_labelWeight m).comp
        (measurable_pi_apply 1)))
  refine ⟨F, ?_, fun i => ?_⟩
  · intro u v
    change (A.form d).B (dilationFrame hLp u) (dilationFrame hLp v) = _
    rw [A.form_B, hEval, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg Complex.re
      (rareReturn_dilated_pair_symbol hLp (fun k => K k i) (i 0) (i 1) (i 2) (frameRep d) u v)
  · let D := C*J*L⁻¹*L^e
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hW (x : Space3) : 0 ≤ (fun k => (1+‖k‖)^(m+1)) x := by positivity
    have hBnd (x : Space3) : MemLp (fun y => K₁ i (planeTriple (x,y))) 2 volume ∧
        (∫ y, ‖K₁ i (planeTriple (x,y))‖^2) ≤ D^2 * (fun k => (1+‖k‖)^(m+1)) x ^ 2 := by
      have h := hFib A hJ.le (hKm i) (fun k => hRatio k i) (fun k => hZero k i) hL x
      exact ⟨h.1, h.2.trans_eq (by dsimp only [D]; rw [mul_pow])⟩
    obtain ⟨hMem, hNorm⟩ := calibration_firstLeg_of_fibre hW (hKm' i) ha haW (i 0) (sq_nonneg D) hBnd
    dsimp only
    have hEq : firstLeg (i 0) (K₁ i) a = fun p : MomentumPair =>
        F i p * (labelWeight m p.1 : ℂ) := by
      funext p
      have hk : planeTriple (-p.1 - p.2, p.1) 1 = p.1 := rfl
      simp only [F, K₁, firstLeg, hk]
      ring
    rw [hEq] at hMem hNorm
    exact ⟨hMem, hNorm.trans_eq (by dsimp only [D]; rw [← mul_pow])⟩

end QG.Scalar.Geometry
