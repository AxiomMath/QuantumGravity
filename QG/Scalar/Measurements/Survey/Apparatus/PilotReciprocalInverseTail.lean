import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalNarrowFrame

/-! Inverse half-power leakage on the original momentum carrier. -/

noncomputable section

open MeasureTheory Set Metric
open scoped Classical SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources
open private infraredBallWeight infraredBallWeight_integrable infraredBallWeight_scale
  sq_integrable sq_momentumWeight from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredSplit

open private momentumSlice_valid from QG.Boson.Labels

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem sq_le_orderTwo (f : Amp) (k : Space3) :
    ScalarModel.sq f k ≤ ScalarModel.sq (xWeight 2 f) k := by
  unfold ScalarModel.sq
  apply Finset.sum_le_sum
  intro i _
  have hw : 1 ≤ bracket k ^ 2 := by
    rw [bracket, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg ‖k‖]
  simp only [xWeight, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) hw) 2

/-- The exact low-ball volume controls the singular multiplier. On the
same exterior and above the splitting radius the ordinary tail pays the
price. All integrals use the original momentum Lebesgue measure. -/
theorem grazingInverseTail_split {f : Amp}
    (hg : Amplitude (weightedAmp f momentumWeight)) (h₂ : X 2 f)
    {U : Set Space3} {r A : ℝ} (hr : 0 < r)
    (low : ∀ k, ‖k‖ < r → ∀ i, ‖f k i‖ ≤ A) :
    (∫ k in U, ScalarModel.sq (weightedAmp f momentumWeight) k) ≤
      r⁻¹ * (∫ k in U, ScalarModel.sq (xWeight 2 f) k) +
        ((Fintype.card Component : ℝ) * grazingInfraredBallMass) * r ^ 2 * A ^ 2 := by
  let n : ℝ := Fintype.card Component
  let u := ScalarModel.sq (xWeight 2 f)
  let b := infraredBallWeight r
  have hu : Integrable u := sq_integrable h₂
  have hb : Integrable b := infraredBallWeight_integrable r
  have hb₀ (k : Space3) : 0 ≤ b k :=
    Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) k
  have pointwise (k : Space3) : ScalarModel.sq (weightedAmp f momentumWeight) k ≤
      r⁻¹ * u k + (n * A ^ 2) * b k := by
    rw [sq_momentumWeight]
    have hu₀ : 0 ≤ u k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hk : ‖k‖ < r
    · have hs : ScalarModel.sq f k ≤ n * A ^ 2 := by
        calc
          _ ≤ ∑ _ : Component, A ^ 2 :=
            Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (low k hk i) 2)
          _ = _ := by simp [n, nsmul_eq_mul]
      simp only [b, infraredBallWeight, indicator_of_mem (mem_ball_zero_iff.mpr hk)]
      rw [mul_comm (n * A ^ 2)]
      exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (norm_nonneg k))).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hr.le) hu₀))
    · simp only [b, infraredBallWeight, indicator_of_notMem (fun hmem => hk (mem_ball_zero_iff.mp hmem)),
        mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left (sq_le_orderTwo f k) (inv_nonneg.mpr (norm_nonneg k))).trans
        (mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hr.trans_le (le_of_not_gt hk)) hr).2 (le_of_not_gt hk)) hu₀)
  have hsum := integral_mono (μ := volume.restrict U) (sq_integrable hg).restrict
    (((hu.const_mul r⁻¹).add (hb.const_mul (n * A ^ 2))).restrict) pointwise
  have hball : (∫ k in U, b k) ≤ ∫ k, b k := setIntegral_le_integral hb
    (.of_forall hb₀)
  simp only [Pi.add_apply] at hsum
  rw [integral_add (hu.const_mul r⁻¹).restrict (hb.const_mul (n * A ^ 2)).restrict,
    integral_const_mul, integral_const_mul] at hsum
  calc
    _ ≤ r⁻¹ * (∫ k in U, u k) + (n * A ^ 2) * (∫ k, b k) :=
      hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hball
        (show 0 ≤ n * A ^ 2 by dsimp [n]; positivity)) _)
    _ = _ := by rw [show (∫ k, b k) = r ^ 2 * grazingInfraredBallMass from infraredBallWeight_scale hr]; ring

variable {c : Constants} {x : Realized c} {w : Field x}

/-- After multiplying the exterior squared norm by the carrier frequency,
the joint inverse half-power synthesis has the same rapid order as the
unweighted normalized frame. -/
def GrazingTensorPairedInverseTail (E : BumpFrame w) (K : ℝ)
    (κ : Space3) (radius D : ℝ) : Prop :=
  ∀ a, K * (∫ k in (pairedCarriers κ radius)ᶜ, ScalarModel.sq
      (weightedAmp (grazingTensorFourier E a) momentumWeight) k) ≤
    (D * grazingSlotNorm a) ^ 2

/-- Convert pointwise decay at the origin and a normalized order-two tail
to a normalized inverse half-power tail, with the fixed physical measure. -/
theorem grazingPairedInverseTail_of_low (E : BumpFrame w)
    {K d κRadius ρ Q A B : ℝ} (κ : Space3) (m : ℕ)
    (hK : 0 < K) (hd : 0 < d) (hd₁ : d ≤ 1) (hScale : 1 ≤ K * d ^ 2)
    (hρ : 0 < ρ) (_hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (fee : d⁻¹ ≤ Q * (K * d ^ 2)^4)
    (high : GrazingTensorPairedTail E K κ κRadius (B / (K * d ^ 2)^(m+18)))
    (low : ∀ a k, ‖k‖ < ρ * K → ∀ i,
      (K * Real.sqrt K) * ‖grazingTensorFourier E a k i‖ ≤
        (A / (K * d)^m) * grazingSlotNorm a) :
    GrazingTensorPairedInverseTail E K κ κRadius
      (Real.sqrt (ρ⁻¹ * (Q^4 * B)^2 +
        ((Fintype.card Component : ℝ) * grazingInfraredBallMass) * ρ^2 * A^2) /
        (K * d ^ 2)^m) := by
  intro a
  let f := grazingTensorFourier E a
  let P := K * d ^ 2
  let s := grazingSlotNorm a
  let U := (pairedCarriers κ κRadius)ᶜ
  let C := (Fintype.card Component : ℝ) * grazingInfraredBallMass
  have hP : 0 < P := zero_lt_one.trans_le hScale
  have hKS : 0 < K * Real.sqrt K := mul_pos hK (Real.sqrt_pos.mpr hK)
  have hC : 0 ≤ C := mul_nonneg (by positivity) grazingInfraredBallMass_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hKbound : K ^ 2 ≤ Q ^ 4 * P ^ 18 := by
    calc
      _ = P ^ 2 * (d⁻¹)^4 := by dsimp [P]; field_simp
      _ ≤ P ^ 2 * (Q * P ^ 4)^4 := by gcongr
      _ = _ := by ring
  have hPh : P ≤ K * d :=
    mul_le_mul_of_nonneg_left (by simpa [pow_two] using mul_le_mul_of_nonneg_right hd₁ hd.le) hK.le
  have hD : A / (K * d)^m ≤ A / P^m :=
    div_le_div_of_nonneg_left hA (pow_pos hP _) (pow_le_pow_left₀ hP.le hPh _)
  have hlo (k : Space3) (hk : ‖k‖ < ρ * K) (i : Component) :
      ‖f k i‖ ≤ (A / P^m * s) / (K * Real.sqrt K) :=
    (le_div_iff₀ hKS).2 (by simpa only [mul_comm (‖f k i‖), f, s] using
      ((low a k hk i).trans (mul_le_mul_of_nonneg_right hD hs)))
  have hhi : K ^ 2 * (B / P^(m+18)) * s ≤ (Q^4 * B / P^m) * s := by
    calc
      _ ≤ (Q^4 * P^18) * (B / P^(m+18)) * s := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  have h₂ : X 2 f := grazingTensorFourier_smooth E a 2
  have hg : Amplitude (weightedAmp f momentumWeight) := momentumSlice_valid (grazingTensorSlice E a)
  have hSplit := grazingInverseTail_split hg h₂ (U := U) (mul_pos hρ hK) hlo
  have hTail := (high a).trans (pow_le_pow_left₀ (by positivity) hhi 2)
  have hRoot : 0 ≤ ρ⁻¹ * (Q^4 * B)^2 + C * ρ^2 * A^2 := by positivity
  change K * (∫ k in U, ScalarModel.sq (weightedAmp f momentumWeight) k) ≤ _
  calc
    _ ≤ K * ((ρ * K)⁻¹ * ((Q^4 * B / P^m) * s)^2 +
        C * (ρ * K)^2 * ((A / P^m * s) / (K * Real.sqrt K))^2) :=
      mul_le_mul_of_nonneg_left
        (hSplit.trans (add_le_add (mul_le_mul_of_nonneg_left hTail
          (show 0 ≤ (ρ * K)⁻¹ by positivity)) le_rfl)) hK.le
    _ = _ := by
      change _ = (Real.sqrt (ρ⁻¹ * (Q^4 * B)^2 + C * ρ^2 * A^2) / P^m * s)^2
      conv_rhs => rw [mul_pow, div_pow, Real.sq_sqrt hRoot]
      simp only [mul_pow, div_pow, Real.sq_sqrt hK.le]
      field_simp

/-- Rapid pointwise leakage on the whole low ball for every normalized
real column of the installed modulated bank, uniformly in its size. -/
theorem grazingInstalled_lowPointwise_of_modulatedBank
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) {ρ C g : ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hg : 0 < g) (m : ℕ) :
    ∃ A ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) (T : Fin E.n → TT) {L K d : ℝ},
      0 < L → 0 < K → 0 < d → d ≤ 1 →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (E.n : ℝ) ≤ C ^ 2 * (K * d ^ 2) ^ 3 →
      (∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a)) →
      ∀ (correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ)),
      (∀ a, grazingTensorSlice E a = ∑ j, (correct a j) • ((T j, 0) : Slice)) →
      ∀ (z : Space3) (ξ : Fin E.n → Space3)
        (ePlus eMinus : Fin E.n → Axis → Axis → 𝓢(Space3, ℂ)),
      (∀ j, 2 * ρ * K ≤ ‖ξ j‖) →
      (∀ j i l q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus j i l) ≤ S q / d) →
      (∀ j i l q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus j i l) ≤ S q / d) →
      (∀ j i l (y : Space3), ((T j).val i l (z + d • y) : ℂ) =
        (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          (grazingCarrierPhase (ξ j) (d • y) * ePlus j i l y +
            grazingCarrierPhase (-ξ j) (d • y) * eMinus j i l y)) →
      ∀ a k, ‖k‖ < ρ * K → ∀ i,
      (K * Real.sqrt K) * ‖grazingTensorFourier E a k i‖ ≤
        (A / (K * d)^m) * grazingSlotNorm a := by
  obtain ⟨A, hA, bound⟩ := grazingProfile_lowPointwise S hS hρ m
  refine ⟨A * C / g, by positivity, ?_⟩
  intro c x w E T L K d hL hK hd hd₁ axes count lower correct install z ξ ePlus eMinus
    carrier plus minus profile a k hk i
  have he : grazingTensorFourier E a = rawTensorFourier T (correct a) := by
    rw [grazingTensorFourier, install]
    rfl
  have ha : grazingSlotNorm (correct a) ≤ grazingSlotNorm a / g := by
    apply (le_div_iff₀ hg).2
    simpa only [mul_comm _ g, ← he, grazingTensorFourier_norm E hL hK axes] using lower (correct a)
  have hP := pow_pos (mul_pos hK hd) m
  have tails (j : Fin E.n) (k : Space3) (hk : ‖k‖ < ρ * K) (i : Component) :
      ‖fourierSlice (T j, 0) k i‖ ≤ A * Real.sqrt d / ((K * d)^3 * (K * d)^m) := by
    cases i with
    | inl il =>
      obtain ⟨i, l⟩ := il
      change ‖transform ((T j).val i l) k‖ ≤ _
      rw [← transformSchwartz_apply]
      exact bound hd hK ((T j).val i l) (ePlus j i l) (eMinus j i l) z (ξ j)
        (carrier j) (plus j i l) (minus j i l) (profile j i l) k hk
    | inr i =>
      change ‖transform (0 : Test) k‖ ≤ _
      rw [← transformSchwartz_apply, map_zero, zero_apply, norm_zero]
      positivity
  rw [he]
  calc
    _ ≤ (A * C * Real.sqrt d / (K * d)^m) * grazingSlotNorm (correct a) :=
      grazingRawTensorFourier_low T hK hd hA hC count tails (correct a) k hk i
    _ ≤ (A * C * 1 / (K * d)^m) * (grazingSlotNorm a / g) := by
      have hroot : Real.sqrt d ≤ 1 := by simpa using Real.sqrt_le_sqrt hd₁
      have hn : 0 ≤ grazingSlotNorm (correct a) := Real.sqrt_nonneg _
      gcongr
    _ = _ := by ring

end QG.Scalar.Laboratory.NativePilotAdmission
