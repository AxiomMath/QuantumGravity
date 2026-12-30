import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

/-! Weighted bounds for the polarized and diagonal velocities of an
active Newton shell after undoing the incident dilation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000

variable {c : Constants} {N : ℕ} {H : Hilbert}

private theorem velocity_stage_price {j : ℝ} (hj : 1 ≤ j) :
    wickVertexDyadicStageLength j ^ 123 ≤ (18:ℝ)^123 * j^8 := by
  have hj₀ := zero_lt_one.trans_le hj
  have hLog : 0 ≤ Real.log j := Real.log_nonneg hj
  have hLogLog : Real.log (1 + Real.log j) ≤ Real.log j := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by positivity)]
  have hPower := Real.log_le_rpow_div hj₀.le (by norm_num : (0:ℝ) < 1/16)
  have hOne : 1 ≤ j^(1/16:ℝ) := Real.one_le_rpow hj (by norm_num)
  have hLength : wickVertexDyadicStageLength j ≤ 18*j^(1/16:ℝ) := by
    unfold wickVertexDyadicStageLength
    linarith only [hLogLog, hPower, hOne]
  have hPositive : 0 ≤ wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    exact add_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right hLog))
  calc
    _ ≤ (18*j^(1/16:ℝ))^123 := pow_le_pow_left₀ hPositive hLength _
    _ = (18:ℝ)^123 * j^(123/16:ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hj₀.le]
      congr 2
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [← Real.rpow_natCast j 8]; exact Real.rpow_le_rpow_of_exponent_le hj (by norm_num))
      (by positivity)

private theorem velocity_annular_weight (w : SplittingWindows N c) (i m : ℕ) {L : ℝ}
    (hL : 0 < L) (hRadius : L ≤ idealColourCutRadius w i) {a : Amp} (ha : Amplitude a)
    (hs : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → a k = 0) :
    let R := idealColourCutRadius w i
    let ℓ := wickVertexDyadicStageLength (w.J i)
    let u := dilate L⁻¹ a
    Amplitude (weightAmp (labelWeight m) u) ∧
      normAmp (weightAmp (labelWeight m) u) ≤ (25 * (7:ℝ)^m * ℓ * (R/L)) * normAmp a := by
  intro R ℓ u
  let I := (fun k : Space3 => L⁻¹ • k) ⁻¹' idealColourLocalRegion w i
  have hR : 0 < R := hL.trans_le hRadius
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w i).1
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hRatio : 1 ≤ R/L := (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hRadius)
  have hProd : 1 ≤ ℓ*(R/L) := one_le_mul_of_one_le_of_one_le hℓ hRatio
  have hI : MeasurableSet I := (idealColourLocalRegion_measurable w i).preimage
    (by fun_prop : Measurable (fun k : Space3 => L⁻¹ • k))
  have hu : Amplitude u := dilate_valid (inv_pos.mpr hL) ha
  have huSupport : ∀ᵐ k ∂volume, k ∉ I → u k = 0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_ne_zero hL.ne')).ae hs] with k hk hOut
    have hZero : a (L⁻¹ • k) = 0 := hk hOut
    funext l
    change _ * a (L⁻¹ • k) l = (0 : ℂ)
    rw [hZero, Pi.zero_apply, mul_zero]
  have hWeight (k : Space3) (hk : k ∈ I) : |labelWeight m k| ≤ 25*(7:ℝ)^m*ℓ*(R/L) := by
    have hk' : ‖L⁻¹ • k‖ ∈ Icc (1/(24*R*ℓ)) (6/R) := hk
    have hNorm : ‖k‖ = L * ‖L⁻¹ • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    have hUpper : ‖k‖ ≤ 6 := calc
      _ = L * ‖L⁻¹ • k‖ := hNorm
      _ ≤ L*(6/R) := mul_le_mul_of_nonneg_left hk'.2 hL.le
      _ ≤ R*(6/R) := mul_le_mul_of_nonneg_right hRadius (by positivity)
      _ = _ := by field_simp
    have hLower : (24*ℓ*(R/L))⁻¹ ≤ ‖k‖ := calc
      _ = L*(1/(24*R*ℓ)) := by field_simp
      _ ≤ L * ‖L⁻¹ • k‖ := mul_le_mul_of_nonneg_left hk'.1 hL.le
      _ = _ := hNorm.symm
    have hD : 0 < 24*ℓ*(R/L) := by positivity
    have hk₀ := (inv_pos.mpr hD).trans_le hLower
    have hD₁ : 1 ≤ 24*ℓ*(R/L) := by linarith only [hProd, mul_assoc (24:ℝ) ℓ (R/L)]
    have hSing : ‖k‖^(-3/4:ℝ) ≤ 24*ℓ*(R/L) := calc
      _ = (‖k‖⁻¹)^(3/4:ℝ) := by
        rw [show (-3/4:ℝ) = -(3/4:ℝ) by ring, Real.inv_rpow hk₀.le, Real.rpow_neg hk₀.le]
      _ ≤ (24*ℓ*(R/L))^(3/4:ℝ) := Real.rpow_le_rpow (inv_nonneg.mpr hk₀.le)
        ((inv_le_comm₀ hk₀ hD).mpr hLower) (by norm_num)
      _ ≤ _ := by
        conv_rhs => rw [← Real.rpow_one (24*ℓ*(R/L))]
        exact Real.rpow_le_rpow_of_exponent_le hD₁ (by norm_num)
    have hPoly : (1+‖k‖)^m ≤ (7:ℝ)^m := pow_le_pow_left₀ (by positivity) (by linarith only [hUpper]) _
    have hSum : 1 + ‖k‖^(-3/4:ℝ) ≤ 25*ℓ*(R/L) := by
      rw [mul_assoc] at hSing ⊢
      linarith only [hSing, hProd]
    rw [abs_of_nonneg (labelWeight_nonneg m k), labelWeight]
    calc
      _ ≤ (7:ℝ)^m * (25*ℓ*(R/L)) := mul_le_mul hPoly hSum (by positivity) (by positivity)
      _ = _ := by ac_rfl
  obtain ⟨hv, hNorm⟩ := pulse_weight_indicator hu hI (LabelBounds.measurable_labelWeight m)
    (by positivity : 0 ≤ 25*(7:ℝ)^m*ℓ*(R/L)) hWeight
  have he : weightAmp (labelWeight m) (I.indicator u) =ᵐ[volume] weightAmp (labelWeight m) u := by
    filter_upwards [huSupport] with k hk
    by_cases h : k ∈ I
    · rw [weightAmp, weightAmp, indicator_of_mem h]
    · rw [weightAmp, weightAmp, indicator_of_notMem h, hk h]
  refine ⟨amplitude_of_ae_eq hv he, ?_⟩
  rw [← normAmp_ae_eq he, ← normAmp_dilate (inv_pos.mpr hL) a]
  exact hNorm

private theorem velocity_shell_price (w : SplittingWindows N c) (m : ℕ) {L : ℝ} (hL : 0 < L)
    {z : Bool} {i : ℕ} (hi : newtonProfileRegion w z L i) {a : Amp} (ha : Amplitude a)
    (hs : ∀ᵐ k ∂volume, k ∉ idealColourLocalRegion w i → a k = 0)
    {K F G : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hNorm : let R := idealColourCutRadius w i
      let ℓ := wickVertexDyadicStageLength (w.J i)
      normAmp a ≤ (K*ℓ^122/R) * (L*(6*L/R)^(3/4:ℝ)*F) * (L*(6*L/R)^(3/4:ℝ)*G)) :
    let u := dilate L⁻¹ a
    let C := 25*(7:ℝ)^m*K*(6:ℝ)^(3/2:ℝ)*18^123
    Amplitude (weightAmp (labelWeight m) u) ∧
      normAmp (weightAmp (labelWeight m) u) ≤ C*(L/idealColourCutRadius w i)*L*F*G := by
  intro u C
  let R := idealColourCutRadius w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hJ : 1 ≤ w.J i := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1
  have hRadius : L ≤ R := (le_mul_of_one_le_right hL.le (one_le_pow₀ hJ)).trans hi.2.1
  have hR : 0 < R := hL.trans_le hRadius
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (idealColourCut_stage w i).1
  have hT : 0 < L/R := div_pos hL hR
  have hT₁ : L/R ≤ 1 := (div_le_one hR).mpr hRadius
  have hStagePower : (w.J i)^8 ≤ (R/L)^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hJ) 32)
      ((le_div_iff₀ hL).mpr (mul_comm L _ ▸ hi.2.1)) (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.rpow_natCast_mul (zero_le_one.trans hJ),
      show (↑(32 : ℕ) : ℝ)*(1/4) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hStage : ℓ^123 * (L/R)^(1/2:ℝ) ≤ (18:ℝ)^123 := calc
    _ ≤ ((18:ℝ)^123 * (R/L)^(1/4:ℝ)) * (L/R)^(1/2:ℝ) := mul_le_mul_of_nonneg_right
      ((velocity_stage_price hJ).trans (mul_le_mul_of_nonneg_left hStagePower (by positivity))) (by positivity)
    _ = (18:ℝ)^123 * (L/R)^(1/4:ℝ) := by
      rw [show R/L = (L/R)⁻¹ by rw [inv_div], Real.inv_rpow hT.le, ← Real.rpow_neg hT.le, mul_assoc,
        ← Real.rpow_add hT]
      norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Real.rpow_le_one hT.le hT₁ (by norm_num)) (by positivity)).trans_eq
      (mul_one _)
  have hPower : (6*L/R)^(3/4:ℝ) * (6*L/R)^(3/4:ℝ) =
      (6:ℝ)^(3/2:ℝ) * ((L/R)^(1/2:ℝ)*(L/R)) := by
    rw [show 6*L/R = 6*(L/R) by ring, ← Real.rpow_add (by positivity),
      show (3/4:ℝ)+3/4 = 3/2 by norm_num, Real.mul_rpow (by norm_num) hT.le,
      ← Real.rpow_add_one hT.ne']
    norm_num
  have hCancel : (R/L)*R⁻¹*L = 1 := by field_simp
  obtain ⟨hu, hWeight⟩ := velocity_annular_weight w i m hL hRadius ha hs
  refine ⟨hu, hWeight.trans ?_⟩
  dsimp only at hNorm
  calc
    _ ≤ (25*(7:ℝ)^m*ℓ*(R/L)) * ((K*ℓ^122/R)*(L*(6*L/R)^(3/4:ℝ)*F)*(L*(6*L/R)^(3/4:ℝ)*G)) :=
      mul_le_mul_of_nonneg_left hNorm (by positivity)
    _ = (25*(7:ℝ)^m*K) * (ℓ^122*ℓ) * ((6*L/R)^(3/4:ℝ)*(6*L/R)^(3/4:ℝ)) *
        ((R/L)*R⁻¹*L) * L * F * G := by rw [div_eq_mul_inv (K*ℓ^122) R]; ac_rfl
    _ = (25*(7:ℝ)^m*K*(6:ℝ)^(3/2:ℝ)) * (ℓ^123*(L/R)^(1/2:ℝ)) * (L/R)*L*F*G := by
      rw [hPower, hCancel, mul_one, ← pow_succ]
      ac_rfl
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStage (by positivity)) hT.le) hL.le) hF) hG

/-- The inverse-dilated polarized velocity has an order-`m` weighted
amplitude with the radius gain of the original active shell. -/
theorem newton_cubic_velocity_polar (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (m : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {B : ℕ → Op H}, PulseContacts C R ρ w S B →
      ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        Amplitude (weightAmp (labelWeight 0) f) → Amplitude (weightAmp (labelWeight 0) g) →
        let hX := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
        let hY := dilate_valid (zero_lt_one.trans_le hL) (line_valid hg L)
        let u := dilate L⁻¹ (idealColourVelocityPolar S c
          (wickVertexDyadic_physicalSymmetry S (B i)) hX hY)
        Amplitude (weightAmp (labelWeight m) u) ∧
          normAmp (weightAmp (labelWeight m) u) ≤ K*(L/idealColourCutRadius w i)*L*
            normAmp (weightAmp (labelWeight 0) f)*normAmp (weightAmp (labelWeight 0) g) := by
  obtain ⟨K, hK, price⟩ := idealColourVelocityPolar_shell_norm C R hρ hρ₀ hρ₁ w S
  refine ⟨25*(7:ℝ)^m*K*(6:ℝ)^(3/2:ℝ)*18^123, by positivity, ?_⟩
  intro B hB L hL i z hi f g hf hg hfW hgW hX hY u
  let A := wickVertexDyadic_physicalSymmetry S (B i)
  have hL₀ := zero_lt_one.trans_le hL
  have hs := (idealColourVelocityPolar_shell_local C R ρ hρ₀ hρ₁ w S i (B i) (hB i) hX hY).1
  apply velocity_shell_price w m hL₀ hi (idealColourVelocityPolar_amplitude S c A hX hY)
    hs hK (show 0 ≤ normAmp (weightAmp (labelWeight 0) f) from Real.sqrt_nonneg _)
    (show 0 ≤ normAmp (weightAmp (labelWeight 0) g) from Real.sqrt_nonneg _)
  have hPrice := price i (B i) (hB i) hX hY
  have hF := newton_cubic_local_center w i hL₀ hf hfW
  have hG := newton_cubic_local_center w i hL₀ hg hgW
  have hFactor : 0 ≤ K * wickVertexDyadicStageLength (w.J i)^122 / idealColourCutRadius w i :=
    div_nonneg (mul_nonneg hK (pow_nonneg (zero_le_one.trans (idealColourCut_stage w i).1) _))
      (zero_le_one.trans (idealColourCut_radius_one w i))
  have hFW : 0 ≤ L * (6*L/idealColourCutRadius w i)^(3/4:ℝ) *
      normAmp (weightAmp (labelWeight 0) f) :=
    mul_nonneg (by positivity [idealColourCut_radius_one w i]) (Real.sqrt_nonneg _)
  exact hPrice.trans (mul_le_mul (mul_le_mul_of_nonneg_left hF hFactor)
    hG (Real.sqrt_nonneg _) (mul_nonneg hFactor hFW))

/-- The same weighted estimate for the original quadratic velocity
on a single inverse-dilated centre. -/
theorem newton_cubic_velocity (C : WickVertexCubeFamily N) (R : WickShellRamp) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (m : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {B : ℕ → Op H}, PulseContacts C R ρ w S B →
      ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
      ∀ {f : Amp} (hf : Amplitude f), Amplitude (weightAmp (labelWeight 0) f) →
        let hX := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
        let u := dilate L⁻¹ (idealColourVelocity S c
          (wickVertexDyadic_physicalSymmetry S (B i)) hX)
        Amplitude (weightAmp (labelWeight m) u) ∧
          normAmp (weightAmp (labelWeight m) u) ≤ K*(L/idealColourCutRadius w i)*L*
            normAmp (weightAmp (labelWeight 0) f)*normAmp (weightAmp (labelWeight 0) f) := by
  obtain ⟨K, hK, price⟩ := idealColourContact_physical_norm C R hρ hρ₀ hρ₁ w S
  let K' := (4/c.hbar)*K
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity [c.quantum]
  refine ⟨25*(7:ℝ)^m*K'*(6:ℝ)^(3/2:ℝ)*18^123, by positivity, ?_⟩
  intro B hB L hL i z hi f hf hfW hX u
  let X := dilate L (L • f)
  let A := wickVertexDyadic_physicalSymmetry S (B i)
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hs, _, hLocal⟩ := idealColourVelocity_shell_local C R ρ hρ₀ hρ₁ w S i (B i) (hB i) hX
  apply velocity_shell_price w m hL₀ hi (idealColourVelocity_amplitude S c A hX)
    hs hK' (show 0 ≤ normAmp (weightAmp (labelWeight 0) f) from Real.sqrt_nonneg _)
    (show 0 ≤ normAmp (weightAmp (labelWeight 0) f) from Real.sqrt_nonneg _)
  dsimp only
  calc
    _ ≤ (4/c.hbar) * ‖A‖ * (normAmp (idealColourLocalCenter w i X))^2 := hLocal
    _ ≤ (4/c.hbar) * (K * wickVertexDyadicStageLength (w.J i)^122 / idealColourCutRadius w i) *
        (L*(6*L/idealColourCutRadius w i)^(3/4:ℝ)*normAmp (weightAmp (labelWeight 0) f))^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (price i (B i) (hB i)) (by positivity [c.quantum]))
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (newton_cubic_local_center w i hL₀ hf hfW) _)
        (sq_nonneg _) (by positivity [c.quantum, idealColourCut_radius_one w i, (idealColourCut_stage w i).1])
    _ = _ := by dsimp only [K']; rw [pow_two]; ring

end QG.Scalar.Fields
