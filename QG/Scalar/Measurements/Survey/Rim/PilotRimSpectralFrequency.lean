import QG.Scalar.Measurements.Survey.Rim.PilotChosenWindowRim
import QG.Scalar.Measurements.Survey.Rim.PilotRimNorm
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralRaw
import QG.Scalar.Measurements.Survey.Rim.PilotRimSpectralWeights

/-! Both registered quadratures of the same flat-normalized rim carrier. -/

noncomputable section
open Set Metric MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Canonical.StationSources QG.Scalar.Laboratory.NativePilotAdmission
open private amplitude_indicator norm_indicator_sq indicator_const_smul
  from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrequencyFields
open private positionSlice_valid momentumSlice_valid from QG.Boson.Labels
open private normAmp_complex_smul from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem rim_axis_position (c : Constants) (K : ℝ) (f : TT) :
    pilotChosenRimAxis c 0 K f =
      (fieldScale c.hbar * (Real.sqrt (c.hbar / K) : ℂ)) •
        weightedAmp (fourierSlice (f,0)) positionWeight := by
  rw [pilotChosenRimAxis, ite_eq_left rfl, amplitude_eq_weighted c.quantum]
  have hz : weightedSlice momentumWeight (0 : Slice) = 0 := by
    funext k i
    simp [weightedSlice, fourierSlice_zero]
  rw [hz, smul_zero, add_zero, ← Complex.coe_smul, smul_smul, mul_comm]
  rfl

private theorem rim_axis_momentum (c : Constants) (K : ℝ) (f : TT) (i : Fin 6) (hi : i ≠ 0) :
    pilotChosenRimAxis c i K f =
      (fieldScale c.hbar * (Real.sqrt (c.hbar * K) : ℂ) * Complex.I) •
        weightedAmp (fourierSlice (f,0)) momentumWeight := by
  rw [pilotChosenRimAxis, ite_eq_right hi, amplitude_eq_weighted c.quantum]
  have hz : weightedSlice positionWeight (0 : Slice) = 0 := by
    funext k j
    simp [weightedSlice, fourierSlice_zero]
  rw [hz, zero_add, ← Complex.coe_smul, smul_smul, smul_smul]
  rw [mul_comm (Real.sqrt (c.hbar*K) : ℂ) (fieldScale c.hbar)]
  rfl

private theorem rim_frequencyTail_smul {U : Set Space3} {a : Amp} {C : ℝ}
    (z : ℂ) (h : frequencyTail C U a) : frequencyTail (‖z‖ * C) U (z • a) := by
  change Amplitude (Uᶜ.indicator (z • a)) ∧ normAmp (Uᶜ.indicator (z • a)) ≤ _
  rw [indicator_const_smul]
  exact ⟨amplitude_smul z h.1, (normAmp_complex_smul h.1 z).le.trans
    (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))⟩

private theorem rim_axis_smul (c : Constants) (i : Fin 6) (K t : ℝ) (f : TT) :
    pilotChosenRimAxis c i K (t • f) = (t : ℂ) • pilotChosenRimAxis c i K f := by
  by_cases hi : i = 0
  · simp only [pilotChosenRimAxis, hi, ite_true]
    rw [show (((t • f,0),0) : Label) = t • (((f,0),0) : Label) by
      simp only [Prod.smul_mk,smul_zero]]
    rw [amplitude_smul_label, Complex.coe_smul, smul_comm]
  · simp only [pilotChosenRimAxis, ite_eq_right hi]
    rw [show ((0,t • f,0) : Label) = t • ((0,f,0) : Label) by
      simp only [Prod.smul_mk,smul_zero]]
    rw [amplitude_smul_label, Complex.coe_smul, smul_comm]

private theorem rim_frequencyTail_of_integrals (c : Constants) (i : Fin 6) (f : TT)
    {U : Set Space3} (hU : MeasurableSet U) {K D : ℝ} (hK : 0 < K) (hD : 0 ≤ D)
    (q : (∫ k in Uᶜ, ScalarModel.sq (weightedAmp (fourierSlice (f,0)) positionWeight) k) ≤ K*D^2)
    (p : K * (∫ k in Uᶜ, ScalarModel.sq (weightedAmp (fourierSlice (f,0)) momentumWeight) k) ≤ D^2) :
    frequencyTail (‖fieldScale c.hbar‖ * Real.sqrt c.hbar * D) U (pilotChosenRimAxis c i K f) := by
  let sqK := Real.sqrt K
  have hsqK : 0 < sqK := Real.sqrt_pos.mpr hK
  by_cases hi : i = 0
  · subst i
    let a := weightedAmp (fourierSlice (f,0)) positionWeight
    have ha : Amplitude a := positionSlice_valid (f,0)
    have htail : frequencyTail (sqK * D) U a := by
      refine ⟨amplitude_indicator hU.compl ha, ?_⟩
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg hsqK.le hD)
      rw [norm_indicator_sq hU.compl ha, mul_pow, Real.sq_sqrt hK.le]
      exact q
    rw [rim_axis_position]
    convert rim_frequencyTail_smul (fieldScale c.hbar * (Real.sqrt (c.hbar/K) : ℂ)) htail using 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div c.quantum.le]
    dsimp only [sqK]
    field_simp
  · let a := weightedAmp (fourierSlice (f,0)) momentumWeight
    have ha : Amplitude a := momentumSlice_valid (f,0)
    have htail : frequencyTail (D / sqK) U a := by
      refine ⟨amplitude_indicator hU.compl ha, ?_⟩
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (div_nonneg hD hsqK.le)
      rw [norm_indicator_sq hU.compl ha, div_pow, Real.sq_sqrt hK.le]
      exact (le_div_iff₀ hK).mpr (by rwa [mul_comm])
    rw [rim_axis_momentum c K f i hi]
    convert rim_frequencyTail_smul
      (fieldScale c.hbar * (Real.sqrt (c.hbar*K) : ℂ) * Complex.I) htail using 1
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul c.quantum.le]
    dsimp only [sqK]
    field_simp

/-- The exact positive normalization on the shared literal tensor. -/
def pilotRimNormalize (f : TT) : TT := (Real.sqrt (flat (f,0) (f,0)))⁻¹ • f

theorem pilotRimNormalize_flat (f : TT) (hf : 0 < flat (f,0) (f,0)) :
    flat (pilotRimNormalize f,0) (pilotRimNormalize f,0) = 1 := by
  let t := (Real.sqrt (flat (f,0) (f,0)))⁻¹
  have he : ((pilotRimNormalize f,0) : Slice) = t • ((f,0) : Slice) := by
    simp [pilotRimNormalize, t]
  rw [he, Approximation.flat_eq_inner, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← Approximation.flat_eq_inner]
  rw [← mul_assoc, ← pow_two]
  dsimp only [t]
  rw [inv_pow, Real.sq_sqrt hf.le, inv_mul_cancel₀ hf.ne']

/-- Both exact registered quadratures have arbitrary-order exterior leakage on
the same two carrier balls. The estimate includes the inverse half-power
weight on the entire low-frequency ball. -/
theorem pilotRimNormalized_frequencyTail (c : Constants) (χ : ContDiffBump (0 : Space3))
    {lo hi : ℝ} (hlo : 0 < lo) (m : ℕ) :
    ∃ A L : ℝ, 0 ≤ A ∧ 1 ≤ L ∧ ∀ (y p : Space3) {r K : ℝ},
      lo ≤ ‖y‖ → ‖y‖ ≤ hi → ‖p‖ = K → ⟪y,p⟫_ℝ = 0 →
      (hr : 0 < r) → r ≤ min 1 (lo/2) → L ≤ K*r →
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y r, χ.rOut < ‖q‖) →
      let f := pilotRimNormalize (pilotRimTensor χ y p hr K hAnn)
      flat (f,0) (f,0) = 1 ∧
      ∀ i : Fin 6, frequencyTail (A/(r*(K*r)^m)) (pairedCarriers p (K/4))
        (pilotChosenRimAxis c i K f) := by
  obtain ⟨a, _, L, ha, _, hL, flatBounds⟩ := pilotRimTensor_flat_bounds χ (hi := hi) hlo
  obtain ⟨A, B, hA, hB, fourierBounds⟩ := pilotRimTensor_fourier_bounds χ hi m
  let n : ℝ := Fintype.card Component
  let I := grazingInfraredBallMass
  have hI : 0 ≤ I := grazingInfraredBallMass_nonneg
  let R := 4*n*A^2 + n*B^2*I/16
  have hR : 0 ≤ R := by dsimp [R, n]; positivity
  let F := ‖fieldScale c.hbar‖ * Real.sqrt c.hbar
  refine ⟨(Real.sqrt a)⁻¹ * F * Real.sqrt R, L, by dsimp [F]; positivity, hL, ?_⟩
  intro y p r K hy hY hp hTan hr hrup hKr hAnn f
  let g := pilotRimTensor χ y p hr K hAnn
  let U := pairedCarriers p (K/4)
  let P := K*r
  have hP : 1 ≤ P := hL.trans hKr
  have hK : 0 < K := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hr.le)) (zero_lt_one.trans_le hP)
  have hPrice : 0 < r*P^m := by dsimp [P]; positivity
  have hU : MeasurableSet U := measurableSet_ball.union measurableSet_ball
  have hNorm : a ≤ flat (g,0) (g,0) :=
    (flatBounds y p hy hY hp hTan hr hrup hKr hAnn).1.1
  have hNormPos := ha.trans_le hNorm
  refine ⟨pilotRimNormalize_flat g hNormPos, ?_⟩
  intro i
  let W := Real.sqrt R / (r*P^m)
  have hW : 0 ≤ W := div_nonneg (Real.sqrt_nonneg _) hPrice.le
  obtain ⟨hHigh, hLow⟩ := fourierBounds y p hY hp hr (hrup.trans (min_le_left _ _)) hK hP hAnn
  obtain ⟨hq, hm⟩ := pilotRimWeighted_exterior (g,0) (U := Uᶜ) hK hHigh hLow
  have hWsq : W^2 = R / (r*P^m)^2 := by
    dsimp only [W]
    rw [div_pow, Real.sq_sqrt hR]
  have hQ : (∫ k in Uᶜ, ScalarModel.sq (weightedAmp (fourierSlice (g,0)) positionWeight) k) ≤ K*W^2 := by
    refine hq.trans ?_
    rw [hWsq, div_pow]
    have hh : n*A^2 ≤ R := by
      dsimp only [R]
      have : 0 ≤ n*B^2*I/16 := by dsimp [n]; positivity
      linarith only [this, show 0 ≤ n*A^2 by dsimp [n]; positivity]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hh (sq_nonneg (r*P^m))) hK.le
  have hM : K*(∫ k in Uᶜ, ScalarModel.sq (weightedAmp (fourierSlice (g,0)) momentumWeight) k) ≤ W^2 := by
    refine (mul_le_mul_of_nonneg_left hm hK.le).trans ?_
    rw [hWsq]
    have hDec : 1 ≤ P^3 := one_le_pow₀ hP
    have hIR : (P^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hDec
    calc
      K * ((K/4)⁻¹ * (n*(A/(r*P^m))^2)
        + (n*(B*Real.sqrt r/(P^3*P^m))^2)*((K/4)^2*I)) =
          (4*n*A^2 + n*B^2*I/16*(P^3)⁻¹)/(r*P^m)^2 := by
        simp only [div_pow, mul_pow, Real.sq_sqrt hr.le]
        dsimp only [P]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply add_le_add le_rfl
        exact mul_le_of_le_one_right (show 0 ≤ n*B^2*I/16 by dsimp only [n]; positivity) hIR
  have hRaw := rim_frequencyTail_of_integrals c i g hU hK hW hQ hM
  let t := (Real.sqrt (flat (g,0) (g,0)))⁻¹
  have hSM := rim_frequencyTail_smul (t : ℂ) hRaw
  change frequencyTail _ U (pilotChosenRimAxis c i K (pilotRimNormalize g))
  rw [pilotRimNormalize, rim_axis_smul]
  refine ⟨hSM.1, hSM.2.trans ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ t by dsimp only [t]; positivity)]
  have hFactor : (Real.sqrt (flat (g,0) (g,0)))⁻¹ ≤ (Real.sqrt a)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hNorm)
  have hFW : 0 ≤ F * W := by dsimp only [F]; positivity
  calc
    _ ≤ (Real.sqrt a)⁻¹ * (F * W) := mul_le_mul_of_nonneg_right hFactor hFW
    _ = _ := by dsimp only [W]; ring

end QG.Scalar.Measurements.Stations
