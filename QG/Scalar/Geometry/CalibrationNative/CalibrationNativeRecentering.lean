import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCenter
import QG.Scalar.Geometry.CalibrationNative.CalibrationComovingRecenterFibre

/-! Comoving estimate for the actual finite covariance recentering. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Removal Canonical.BH.Calibration
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Geometry.DifferenceProof
open private calibration_weightedPair_bound calibration_weighted_norm_of_tests
  from QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCenter
open private recentered_represents from QG.Scalar.Geometry.Normalization.RecenterWeighted
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem calibrationComoving_shift_weight {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (W : Space3 → ℝ) (hEven : ∀ k, W (-k) = W k)
    (hW : Amplitude (weightAmp W f)) :
    let u := dilate L⁻¹ (frameRep (shift (dilate L f)))
    Amplitude (weightAmp W u) ∧ normAmp (weightAmp W u) ≤ 2 * normAmp (weightAmp W f) := by
  dsimp only
  have he := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
  rw [shiftAmp_dilate, show dilate L⁻¹ (dilate L (shiftAmp f)) = shiftAmp f from
    by simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (shiftAmp f)] at he
  have heW := (he.trans (shift_rep hf).symm).mono fun k hk => show
      weightAmp W (dilate L⁻¹ (frameRep (shift (dilate L f)))) k =
      weightAmp W (frameRep (shift f)) k by simp only [weightAmp, hk]
  obtain ⟨hh, hn⟩ := weighted_shift_bound W hEven hf hW
  exact ⟨(amplitude_congr heW).2 hh, (normAmp_congr heW).trans_le hn⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual recentering in the original coordinates is controlled by
polynomially weighted directions and has the comoving factor `L⁻¹ L^e`. -/
theorem calibrationNativeRecentering_weighted {c : Constants} {x : Realized c}
    (E : Shear c) (hCut : E.cut = x.θ.boundary.cut.cut) (m : ℕ)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ C > (0 : ℝ), ∀ {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
      {R : ℝ}, 1 ≤ length c R → ∀ {s : Amp}, recentered D x R s →
      let W (k : Space3) := (1 + ‖k‖)^(m+1)
      (∀ i, Amplitude (weightAmp W (D.dir i))) →
      Amplitude (weightAmp (labelWeight m) s) ∧ normAmp (weightAmp (labelWeight m) s) ≤
        C * (length c R)⁻¹ * (length c R)^e *
          ∑ i, |D.weight i| * normAmp (weightAmp W (D.dir i)) * normAmp (D.dir i) := by
  obtain ⟨C, hC, hPlane⟩ := calibrationComoving_oneWeightedPlanes E m he he'
  let N := (Fintype.card (Spins 3) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨12 * N * C / c.hbar, by positivity [c.quantum], ?_⟩
  intro p n T D R hL s hs W hw
  let L := length c R
  have hL₀ := zero_lt_one.trans_le hL
  let U := dilationFrame hL₀
  let d (i : Fin D.size) := shift (dilate L (D.dir i))
  let b (i : Fin D.size) := U.symm (d i)
  let q (i : Fin D.size) := ((E.form (d i)).quadraticPart.pullback U)
  let M (i : Fin D.size) := C * L⁻¹ * L^e * normAmp (weightAmp W (dilate L⁻¹ (frameRep (d i))))
  have hM (i : Fin D.size) : 0 ≤ M i := by
    dsimp only [M]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  obtain ⟨w, hwEval, hwEq⟩ := recentered_represents D E hCut hL₀ hs
  let r := U.symm w
  have hrEq : s =ᵐ[volume] configuration r := by
    have ha := dilate_congr_amp (inv_pos.mpr hL₀) hwEq
    have hb := dilate_congr_amp (inv_pos.mpr hL₀) (dilationFrame_configuration hL₀ r)
    rw [show dilationFrame hL₀ r = w from U.apply_symm_apply w] at hb
    have hd (f : Amp) : dilate L⁻¹ (dilate L f) = f := by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL₀) f
    rw [hd] at ha hb
    exact ha.trans hb
  have hrWEq : weightAmp (labelWeight m) s =ᵐ[volume] weightAmp (labelWeight m) (configuration r) :=
    hrEq.mono fun k hk => by simp only [weightAmp, hk]
  have hsW := selectedCut_recentered_comovingWeighted D hL₀ hs m
  have hrW := (amplitude_congr hrWEq).1 hsW
  have hShift (i : Fin D.size) := calibrationComoving_shift_weight hL₀ (D.regular i).1 W
    (fun k => by simp [W]) (hw i)
  have hb (i : Fin D.size) : ‖b i‖ ≤ 2 * normAmp (D.dir i) := by
    rw [show ‖b i‖ = ‖d i‖ from U.symm.norm_map (d i)]
    refine (shift_bound (dilate_valid hL₀ (D.regular i).1)).trans_eq ?_
    simp only [normAmp, dilate_pair hL₀]
  choose F hEval hCost using fun i : Fin D.size => hPlane hL (d i) (hShift i).1
  have hPair (u : realFrameSpace) :
      ⟪r,u⟫_ℝ = ∑ i, (D.weight i / c.hbar) * (q i).B u (b i) := by
    rw [← U.inner_map_map r u, show U r = w from U.apply_symm_apply w, hwEval]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (D.weight i / c.hbar) * ((E.form (d i)).B (U u)) (U (b i))
    rw [show U (b i) = d i from U.apply_symm_apply (d i), E.form_B,
      ← E.swap₂ (d i) (d i) (U u)]
    ring
  let K := 12 * N * C / c.hbar * L⁻¹ * L^e *
    ∑ i, |D.weight i| * normAmp (weightAmp W (D.dir i)) * normAmp (D.dir i)
  have hK : 0 ≤ K := by
    dsimp only [K]
    have hS : 0 ≤ ∑ i : Fin D.size, |D.weight i| * normAmp (weightAmp W (D.dir i)) * normAmp (D.dir i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact mul_nonneg (by positivity [c.quantum]) hS
  have hTest (u u' : realFrameSpace) (v : Space3 → ℝ) (hv₀ : ∀ k, 0 ≤ v k)
      (hv₁ : ∀ k, v k ≤ labelWeight m k)
      (hv : frameRep u' =ᵐ[volume] weightAmp v (frameRep u)) : |⟪r,u'⟫_ℝ| ≤ K * ‖u‖ := by
    have hS (i : Fin D.size) : |(q i).B u' (b i)| ≤ 3*N*(M i * ‖u‖ * ‖b i‖) := by
      rw [show (q i).B u' (b i) = _ from hEval i u' (b i), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have ht : |∑ l : Spins 3,
          (∫ y, F i l y * frameRep u' y.1 (l 1) * frameRep (b i) y.2 (l 2)).re| ≤
            N * (M i * ‖u‖ * ‖b i‖) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _ : Spins 3, M i * ‖u‖ * ‖b i‖ := by
            refine Finset.sum_le_sum fun l _ => (Complex.abs_re_le_norm _).trans ?_
            exact calibration_weightedPair_bound m (fun _ => 1) measurable_const (fun _ => le_rfl)
              (hM i) (by simpa only [Complex.ofReal_one, mul_one] using (hCost i l).1)
              (by simpa only [Complex.ofReal_one, mul_one] using (hCost i l).2)
              hv₀ hv₁ u u' (b i) hv (l 1) (l 2)
          _ = _ := by simp [N, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left ht (by norm_num)).trans_eq (by ring)
    rw [hPair]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [K]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_div, abs_of_pos c.quantum]
    have hwi : 0 ≤ |D.weight i| / c.hbar := div_nonneg (abs_nonneg _) c.quantum.le
    have hCoeff : 0 ≤ C * L⁻¹ * L^e := by positivity
    have hMm : M i ≤ C * L⁻¹ * L^e * (2 * normAmp (weightAmp W (D.dir i))) :=
      mul_le_mul_of_nonneg_left (hShift i).2 hCoeff
    have hProd : M i * ‖u‖ * ‖b i‖ ≤
        (C * L⁻¹ * L^e * (2 * normAmp (weightAmp W (D.dir i)))) * ‖u‖ * (2 * normAmp (D.dir i)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hMm (norm_nonneg _)) (hb i) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCoeff (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (norm_nonneg _))
    calc
      _ ≤ (|D.weight i| / c.hbar) * (3 * N * (M i * ‖u‖ * ‖b i‖)) := mul_le_mul_of_nonneg_left (hS i) hwi
      _ ≤ (|D.weight i| / c.hbar) * (3 * N * ((C * L⁻¹ * L^e *
          (2 * normAmp (weightAmp W (D.dir i)))) * ‖u‖ * (2 * normAmp (D.dir i)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProd (by positivity)) hwi
      _ = _ := by ring
  exact ⟨hsW, (normAmp_congr hrWEq).trans_le (calibration_weighted_norm_of_tests m r hrW hK hTest)⟩

/-- Bare and energy norms suffice for all polynomial weights used in the
one-weighted-leg estimate, with the original Fourier Lebesgue measure. -/
theorem calibration_directionPolynomialWeight (m : ℕ) {f : Amp} (hf : Amplitude f)
    (hEnergy : ScalarModel.X m (toEnergy units f)) :
    let W (k : Space3) := (1+‖k‖)^m
    Amplitude (weightAmp W f) ∧
      normAmp (weightAmp W f) ≤ 2^m * normAmp f +
        (2^m / Real.sqrt units.hbar) * xNorm m (toEnergy units f) := by
  intro W
  let g (k : Space3) := if ‖k‖ ≤ 1 then W k else 0
  let h (k : Space3) := if ‖k‖ ≤ 1 then 0 else W k
  let v (k : Space3) := bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)
  have hG : Measurable g := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by dsimp only [W]; fun_prop) measurable_const
  have hH : Measurable h := Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const (by dsimp only [W]; fun_prop)
  have hWeight : weightAmp v f = xWeight m (toEnergy units f) := by
    funext k
    change (bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)) • f k =
      (bracket k ^ m) • (Real.sqrt (units.hbar * ‖k‖) • f k)
    exact (smul_smul _ _ _).symm
  have hWE : Amplitude (weightAmp v f) := by rw [hWeight]; exact hEnergy
  have hOne : weightAmp (fun _ => 1) f = f := by
    funext k
    exact one_smul ℝ _
  have hOneA : Amplitude (weightAmp (fun _ => 1) f) := by rwa [hOne]
  have hg := (weightAmp_budget hf hG hOneA (by positivity : 0 ≤ (2 : ℝ)^m)
    (fun k => by
      by_cases hk : ‖k‖ ≤ 1
      · dsimp only [g, W]
        rw [ite_eq_left hk, abs_of_nonneg (by positivity), abs_one, mul_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      · simp only [g, ite_eq_right hk, abs_zero, abs_one, mul_one]; positivity))
  have hh := (weightAmp_budget hf hH hWE
    (by positivity [units.quantum] : 0 ≤ (2 : ℝ)^m / Real.sqrt units.hbar) (fun k => by
      have hv₀ : 0 ≤ v k := by unfold v bracket; positivity
      by_cases hk : ‖k‖ ≤ 1
      · simp only [h, ite_eq_left hk, abs_zero, abs_of_nonneg hv₀]
        positivity [units.quantum]
      · have hk' : 1 ≤ ‖k‖ := le_of_not_ge hk
        have hbr : ‖k‖ ≤ bracket k := by
          unfold bracket
          exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
        have ht : 1 + ‖k‖ ≤ 2 * bracket k := by linarith
        have hP := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖k‖) ht m
        have hS : 1 ≤ Real.sqrt ‖k‖ := Real.one_le_sqrt.mpr hk'
        have hS₀ := Real.sqrt_pos.mpr units.quantum
        simp only [h, ite_eq_right hk, W, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖k‖)^m),
          abs_of_nonneg hv₀]
        calc
          _ ≤ (2 * bracket k)^m := hP
          _ ≤ (2 * bracket k)^m * Real.sqrt ‖k‖ := le_mul_of_one_le_right (by unfold bracket; positivity) hS
          _ = _ := by
            dsimp only [v]
            rw [mul_pow, Real.sqrt_mul units.quantum.le]
            field_simp))
  have hAdd : weightAmp W f = weightAmp g f + weightAmp h f := by
    funext k
    by_cases hk : ‖k‖ ≤ 1 <;> simp [weightAmp, g, h, hk]
  rw [hAdd]
  refine ⟨amplitude_add hg.1 hh.1, (normAmp_add_bound hg.1 hh.1).trans ?_⟩
  have hgN := hg.2
  have hhN := hh.2
  rw [hOne] at hgN
  rw [hWeight] at hhN
  exact add_le_add hgN hhN

/-- A common comoving norm bound for every recentering of the native
covariance data on the original compact dates at a fixed stage. -/
theorem calibrationNativeRecentering_compact {c : Constants} (x : Realized c)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n m : ℕ)
    (iso : ∀ a, normAmp (A.y a) = 0 →
      ∀ f, Amplitude f → normAmp ((A.tangent a prior.date).direct f) = normAmp f)
    (reg : ∀ a, normAmp (A.y a) ≠ 0 → ∀ j : Fin (prior.count n),
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (prior.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a prior.date).inverse (Complex.I • prior.e j)))) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ K, ∀ {R : ℝ}, 1 ≤ length c R → ∀ {s : Amp},
      recentered (nativeCalibrationDifference A prior a n (iso a) (reg a)) x R s →
      Amplitude (weightAmp (labelWeight m) s) ∧ normAmp (weightAmp (labelWeight m) s) ≤ C := by
  obtain ⟨_, _, hShear⟩ := shear_exists c
  obtain ⟨E, hE, _⟩ := hShear x.θ.boundary.cut.cut
  obtain ⟨C, hC, hBound⟩ := calibrationNativeRecentering_weighted E hE m
    (show (0 : ℝ) < 1/4 by norm_num) le_rfl
  obtain ⟨L, hL, hInv⟩ := continuation_prior_inverse_norm A hK
  obtain ⟨M, hM, _, _, hPower⟩ := (Dirichlet.compact_inverse_prior A prior n hK).2 (m+1)
  let B := 2 + (prior.count n : ℝ) * L^2
  let V := 2^(m+1) * (B * L) + (2^(m+1) / Real.sqrt units.hbar) * (B * M)
  let W (k : Space3) := (1 + ‖k‖)^(m+1)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity [units.quantum]
  refine ⟨C * ((prior.count n : ℝ) * (V * (B * L))), by positivity, ?_⟩
  intro a ha R hR s hs
  let D := nativeCalibrationDifference A prior a n (iso a) (reg a)
  have hNonblank : normAmp (A.y a) ≠ 0 := continuation_calibration_nonblank A a
  let D' := covarianceDifference prior n (A.tangent a prior.date) (reg a hNonblank)
  have hD : D = D' := by unfold D nativeCalibrationDifference; rw [dite_eq_right hNonblank]
  have hDprice : (∀ j, Amplitude (weightAmp W (D.dir j))) ∧
      (∑ i, |D.weight i| * normAmp (weightAmp W (D.dir i)) * normAmp (D.dir i)) ≤
        (prior.count n : ℝ) * (V * (B * L)) := by
    rw [hD]
    have hBase := covarianceDifference_amplitudeBound prior n (A.tangent a prior.date) (reg a hNonblank)
      (fun j => hInv a ha j)
    have hEn := covarianceDifference_directionBound prior n (m+1) (A.tangent a prior.date)
      (reg a hNonblank) (fun j => hInv a ha j) (fun j => (hPower a ha j).1)
    have haW (j : Fin D'.size) := calibration_directionPolynomialWeight (m+1) (D'.regular j).1
      ((D'.regular j).2 (m+1))
    have hWt (j : Fin D'.size) : normAmp (weightAmp W (D'.dir j)) ≤ V := by
      refine (haW j).2.trans ?_
      dsimp only [V]
      exact add_le_add (mul_le_mul_of_nonneg_left (hBase j) (by positivity))
        (mul_le_mul_of_nonneg_left (hEn j) (by positivity [units.quantum]))
    refine ⟨fun j => (haW j).1, ?_⟩
    calc
      _ ≤ ∑ i, |D'.weight i| * (V * (B * L)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hWt i) (hBase i) (Real.sqrt_nonneg _) hV) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, covarianceDifference_totalWeight]
  obtain ⟨hsW, hsN⟩ := hBound D hR hs hDprice.1
  refine ⟨hsW, hsN.trans ?_⟩
  let r := length c R
  have hr := zero_lt_one.trans_le hR
  have heq : C * r⁻¹ * r^(1/4 : ℝ) = C * r^(-(3/4) : ℝ) := by
    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hr]
    norm_num [r]
  change C * r⁻¹ * r^(1/4 : ℝ) * _ ≤ _
  rw [heq]
  have hRad : r^(-(3/4) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
  have hCoeff : 0 ≤ C * r^(-(3/4) : ℝ) := by positivity
  exact mul_le_mul (mul_le_of_le_one_right hC.le hRad) hDprice.2
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    hC.le

end QG.Scalar.Geometry
