import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCollarMomentum
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail

/-! Exact Cauchy data and simultaneous derivative estimates for gated collar inputs. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ComplexConjugate ContDiff SchwartzMap

namespace QG.Scalar.Binding

open PressureFillingCauchyInverse (sliceOfPotentials)
open PressureFillingOneParticle (physicalAmp)
open PressureFillingSemiclassical (exteriorProjection)
open PressureFillingSmoothCollarMomentum (gatedCollarMomentum gatedCollarMomentum_spec)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators)
open PressureFillingWeylTraceRemainder (fillingTT_gate)
open private cauchyPart parts_inverse from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCauchyInverse
open private collarFourier collarFourier_ae positionFourier_integrable_moments
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCollarMomentum

/-- The Fourier profiles of the scalar tests and the inverse fourth-order TT
potentials in the actual Cauchy inverse at field parameter `ℏ`. -/
structure CollarCauchyRead (ℏ : ℝ) (f : Amp) (q p : Test) (Q P : TensorTest) : Prop where
  positionScalar : ∀ k, transformSchwartz q k =
    (Real.sqrt (2 * ℏ) * ‖k‖ ^ (-1 / 2 : ℝ) : ℝ) * cauchyPart false f k sc
  momentumScalar : ∀ k, transformSchwartz p k =
    (Real.sqrt (2 * ℏ) * ‖k‖ ^ (1 / 2 : ℝ) : ℝ) * cauchyPart true f k sc
  positionTensor : ∀ i j k, transformSchwartz (Q i j) k =
    (Real.sqrt (2 * ℏ) * ‖k‖ ^ (-9 / 2 : ℝ) : ℝ) * cauchyPart false f k (.inl (i, j))
  momentumTensor : ∀ i j k, transformSchwartz (P i j) k =
    (Real.sqrt (2 * ℏ) * ‖k‖ ^ (-7 / 2 : ℝ) : ℝ) * cauchyPart true f k (.inl (i, j))

private theorem cauchyAmplitude_of_slices {ℏ : ℝ} (hℏ : 0 < ℏ) {f : Amp} (hf₀ : f 0 = 0)
    {q p : Test} {Q P : TensorTest}
    (hq : ∀ k, k ≠ 0 → ∀ i, fourierSlice (sliceOfPotentials q Q) k i =
      (Real.sqrt (2 * ℏ) * ‖k‖ ^ (-1 / 2 : ℝ) : ℝ) * cauchyPart false f k i)
    (hp : ∀ k, k ≠ 0 → ∀ i, fourierSlice (sliceOfPotentials p P) k i =
      (Real.sqrt (2 * ℏ) * ‖k‖ ^ (1 / 2 : ℝ) : ℝ) * cauchyPart true f k i) :
    amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) = f := by
  let s := Real.sqrt (2 * ℏ)
  funext k i
  by_cases hk : k = 0
  · subst k
    simp [amplitude, hf₀]
  have hK := norm_pos_iff.2 hk
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have hW : (Real.sqrt ‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hK).ne'
  rw [amplitude_eq_weighted hℏ]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, weightedSlice,
    hq k hk, hp k hk, fieldScale, ← show s = Real.sqrt (2 * ℏ) from rfl, momentumWeight, positionWeight,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hK.le, ← Real.sqrt_eq_rpow,
    Complex.ofReal_mul, Complex.ofReal_inv, cauchyPart, ite_false, ite_true, Bool.false_eq_true]
  rw [show (Real.sqrt (2 * ℏ) : ℂ) = s from rfl]
  field_simp [hs, hW]
  linear_combination (realMate f k i - f k i) * Complex.I_sq

/-- A single choice of each real Cauchy potential simultaneously has the
exact gated amplitude and all four Cauchy Fourier profiles. -/
theorem exists_gatedCollarCauchy {b α β δ ε αGate βGate d K a ℏ : ℝ}
    (hK : 0 < K) (ha : 0 < a) (hα : 0 < αGate) (hβ : 0 ≤ βGate) (hd : 0 < d) (hℏ : 0 < ℏ)
    (W : FillingOperators b α β δ ε αGate βGate d K)
    (h : ComponentSpace Component)
    (hSupp : ∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0)
    (z : ℂ) :
    let f := z • gatedCollarMomentum αGate βGate d K a h
    ∃ q p : Test, ∃ Q P : TensorTest,
      amplitude ℏ (sliceOfPotentials q Q, sliceOfPotentials p P) = f ∧
      CollarCauchyRead ℏ f q p Q P := by
  intro f
  obtain ⟨hSmooth, hCompact, hScreen, hAnnulus, _⟩ := gatedCollarMomentum_spec hK ha hα hβ hd W h
    (t := Metric.ball (0 : Space3) b) Metric.isBounded_ball (fun j => by
      simpa only [Metric.mem_ball, dist_zero_right] using hSupp j)
  have hf (i : Component) : ContDiff ℝ ∞ (fun k => f k i) := by
    exact contDiff_const.mul (contDiff_pi.mp hSmooth i)
  have hc (i : Component) : HasCompactSupport (fun k => f k i) := by
    have hCoordinate : HasCompactSupport (fun k => gatedCollarMomentum αGate βGate d K a h k i) :=
      hCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun k hk hZero => hk (congrFun hZero i))
    exact hCoordinate.mul_left (f := fun _ => z)
  have hMargin : 0 < αGate * K / a := div_pos (mul_pos hα hK) ha
  have hZero (k : Space3) (hk : ‖k‖ < αGate * K / a) : f k = 0 := by
    change z • gatedCollarMomentum αGate βGate d K a h k = 0
    rw [hAnnulus k (fun hIn => (not_lt_of_ge hk.le) hIn.1), smul_zero]
  have hs (k : Space3) (_ : k ≠ 0) : Screen k (f k) := screen_smul z (hScreen k)
  let s := Real.sqrt (2 * ℏ)
  obtain ⟨q, Q, hq, hQ, hqSlice⟩ := parts_inverse f hf hc hMargin hZero hs false s (-1 / 2)
  obtain ⟨p, P, hp, hP, hpSlice⟩ := parts_inverse f hf hc hMargin hZero hs true s (1 / 2)
  refine ⟨q, p, Q, P, cauchyAmplitude_of_slices hℏ (hZero 0 (by simpa only [norm_zero] using hMargin))
    hqSlice hpSlice, ⟨hq, hp, ?_, ?_⟩⟩
  · simpa only [show (-1 / 2 - 4 : ℝ) = -9 / 2 by norm_num] using hQ
  · simpa only [show (1 / 2 - 4 : ℝ) = -7 / 2 by norm_num] using hP

private theorem gatedCollarMomentum_ae_profile {α β d K a b : ℝ} (ha : 0 < a)
    (h : ComponentSpace Component)
    (hSupp : ∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) :
    gatedCollarMomentum α β d K a h =ᵐ[volume] collarGateProfile α β d K a h := by
  have hIntegrable (j : Component) := (positionFourier_integrable_moments (h j)
    (t := Metric.ball (0 : Space3) b) Metric.isBounded_ball (by
      simpa only [Metric.mem_ball, dist_zero_right] using hSupp j)).1
  filter_upwards [collarFourier_ae h ha hIntegrable] with k hk
  funext i
  change (∑ j, fillingTT_gate α β d ((a / K) • k) i j * collarFourier a h k j) =
    ∑ j, fillingTT_gate α β d ((a / K) • k) i j * physicalAmp a h k j
  rw [hk]

private theorem cauchyPart_ofReal_smul (m : Bool) (s : ℝ) (f : Amp) (k : Space3) (i : Component) :
    cauchyPart m ((s : ℂ) • f) k i = (s : ℂ) * cauchyPart m f k i := by
  cases m <;> simp only [cauchyPart, realMate, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
    ite_false, ite_true, map_mul, Complex.conj_ofReal] <;> ring

private theorem cauchyPart_ae_congr (m : Bool) {f g : Amp} (h : f =ᵐ[volume] g) :
    cauchyPart m f =ᵐ[volume] cauchyPart m g := by
  filter_upwards [h, (Measure.measurePreserving_neg (μ := (volume : Measure Space3))).quasiMeasurePreserving.ae h]
    with k hk hkNeg
  funext i
  simp only [cauchyPart, realMate, hk, show f (-k) = g (-k) from hkNeg]

/-- Lebesgue L² norm of a physical derivative of a real potential, pulled
back to the normalized position chart and restricted to the exterior. -/
def collarDerivativeExteriorNorm {a : ℝ} (ha : 0 < a) (r : ℝ) (is : List Axis) (q : Test) : ℝ :=
  ‖exteriorProjection r ((collarPositionTest ha (collarTestDerivative is q)).toLp 2 volume)‖

private theorem gatedCollarPotentialDerivative_tail {α β d b ρ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ)
    (w : ℝ) (is : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 0 < K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (m : Bool) (i : Component) (q : Test),
          (∀ k, transformSchwartz q k = (Real.sqrt (2 * ℏ) * ‖k‖ ^ w : ℝ) *
            cauchyPart m (z • gatedCollarMomentum α β d K a h) k i) →
          collarDerivativeExteriorNorm ha (b + ρ) is q ≤
            ((K / a) ^ w * (K / a) ^ is.length) *
              (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖))) := by
  obtain ⟨C, hC, hTail⟩ := collarCauchyTestDerivative_tail (b := b) hα hβ hd hρ w is N
  refine ⟨C, hC, ?_⟩
  intro K a hK ha h hSupp ℏ z m i q hq
  let s := Real.sqrt (2 * ℏ)
  let c : ℂ := (s : ℂ) * z
  have hProfile : c • gatedCollarMomentum α β d K a h =ᵐ[volume] c • collarGateProfile α β d K a h := by
    filter_upwards [gatedCollarMomentum_ae_profile (α := α) (β := β) (d := d) (K := K) ha h hSupp] with k hk
    change c • gatedCollarMomentum α β d K a h k = c • collarGateProfile α β d K a h k
    rw [hk]
  have hRead : (transformSchwartz q : Space3 → ℂ) =ᵐ[volume]
      fun k => (‖k‖ ^ w : ℝ) * cauchyPart m (c • collarGateProfile α β d K a h) k i := by
    filter_upwards [cauchyPart_ae_congr m hProfile] with k hk
    rw [hq, ← congrFun hk i, show c • gatedCollarMomentum α β d K a h =
      (s : ℂ) • (z • gatedCollarMomentum α β d K a h) from (mul_smul _ _ _)]
    rw [cauchyPart_ofReal_smul, Complex.ofReal_mul]
    change (s : ℂ) * ((‖k‖ ^ w : ℝ) : ℂ) * _ = _
    ring
  have hc : ‖c‖ = s * ‖z‖ := by
    rw [show c = (s : ℂ) * z from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [collarDerivativeExteriorNorm, hc, mul_assoc] using hTail K a hK ha h hSupp m c i q hRead

/-- One constant for the four exterior derivative estimates. It is fixed by
the gate, collar, derivative list and decay order before any scales, input,
Cauchy parameter, complex prefactor or potential is specified. -/
theorem gatedCollarCauchyDerivative_tail {α β d b ρ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hd : 0 < d) (hρ : 0 < ρ)
    (is : List Axis) (N : ℕ) :
    ∃ C ≥ 0, ∀ (K a : ℝ), 0 < K → ∀ ha : 0 < a,
      ∀ (h : ComponentSpace Component),
        (∀ j : Component, ∀ᵐ x ∂volume, ¬ ‖x‖ < b → h j x = 0) →
        ∀ (ℏ : ℝ) (z : ℂ) (q p : Test) (Q P : TensorTest),
          CollarCauchyRead ℏ (z • gatedCollarMomentum α β d K a h) q p Q P →
          let bound (w : ℝ) := ((K / a) ^ w * (K / a) ^ is.length) *
            (C * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖)))
          collarDerivativeExteriorNorm ha (b + ρ) is q ≤ bound (-1 / 2) ∧
          collarDerivativeExteriorNorm ha (b + ρ) is p ≤ bound (1 / 2) ∧
          (∀ i j, collarDerivativeExteriorNorm ha (b + ρ) is (Q i j) ≤ bound (-9 / 2)) ∧
          (∀ i j, collarDerivativeExteriorNorm ha (b + ρ) is (P i j) ≤ bound (-7 / 2)) := by
  obtain ⟨Cq, hCq, hq⟩ := gatedCollarPotentialDerivative_tail (b := b) hα hβ hd hρ (-1 / 2) is N
  obtain ⟨Cp, hCp, hp⟩ := gatedCollarPotentialDerivative_tail (b := b) hα hβ hd hρ (1 / 2) is N
  obtain ⟨CQ, hCQ, hQ⟩ := gatedCollarPotentialDerivative_tail (b := b) hα hβ hd hρ (-9 / 2) is N
  obtain ⟨CP, hCP, hP⟩ := gatedCollarPotentialDerivative_tail (b := b) hα hβ hd hρ (-7 / 2) is N
  let C := Cq + Cp + CQ + CP
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro K a hK ha h hSupp ℏ z q p Q P hRead bound
  have hBound (D w : ℝ) (hD : D ≤ C) :
      ((K / a) ^ w * (K / a) ^ is.length) *
          (D * (K ^ N)⁻¹ * (Real.sqrt (2 * ℏ) * (‖z‖ * ‖h‖))) ≤ bound w := by
    dsimp [bound]
    gcongr
  refine ⟨(hq K a hK ha h hSupp ℏ z false sc q hRead.positionScalar).trans
      (hBound Cq _ (by dsimp [C]; linarith)),
    (hp K a hK ha h hSupp ℏ z true sc p hRead.momentumScalar).trans
      (hBound Cp _ (by dsimp [C]; linarith)), ?_, ?_⟩
  · intro i j
    exact (hQ K a hK ha h hSupp ℏ z false (.inl (i, j)) (Q i j) (hRead.positionTensor i j)).trans
      (hBound CQ _ (by dsimp [C]; linarith))
  · intro i j
    exact (hP K a hK ha h hSupp ℏ z true (.inl (i, j)) (P i j) (hRead.momentumTensor i j)).trans
      (hBound CP _ (by dsimp [C]; linarith))

end QG.Scalar.Binding
