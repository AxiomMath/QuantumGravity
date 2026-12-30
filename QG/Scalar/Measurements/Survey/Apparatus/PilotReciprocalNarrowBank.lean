import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalHighFrame

/-! Weighted separated Fourier estimates on the original corrected TT bank. -/

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels Canonical Canonical.StationSources

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Exterior of the literal paired carrier balls, with the ordinary
order-two weight on momentum Lebesgue measure. -/
def GrazingTensorPairedTail {c : Constants} {x : Realized c} {w : Field x}
    (E : BumpFrame w) (K : ℝ) (κ : Space3) (radius D : ℝ) : Prop :=
  ∀ a, (∫ k in (pairedCarriers κ radius)ᶜ, ScalarModel.sq
      (xWeight 2 (grazingTensorFourier E a)) k) ≤ (K ^ 2 * D * grazingSlotNorm a) ^ 2

/-- Weighted estimate on any measurable set separated from the literal
signed carriers by at least η K d in the original Fourier coordinate.
The four powers in the envelope fee are accounted for before synthesis. -/
theorem grazingTensorSeparatedTail_of_modulatedBank
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) {V C g η Q : ℝ}
    (hV : 0 ≤ V) (hC : 0 ≤ C) (hg : 0 < g) (hη : 0 < η) (hQ : 0 ≤ Q) (m : ℕ) :
    ∃ D ≥ 0, ∀ {c : Constants} {x : Realized c} {w : Field x}
      (E : BumpFrame w) (T : Fin E.n → TT) {L K d : ℝ},
      0 < L → 1 ≤ K → 0 < d → d ≤ 1 → 1 ≤ K * d ^ 2 →
      d⁻¹ ≤ Q * (K * d ^ 2)^4 →
      (∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j)) →
      (E.n : ℝ) ≤ C ^ 2 * (K * d ^ 2) ^ 3 →
      (∀ a, g * grazingSlotNorm a ≤ normAmp (rawTensorFourier T a)) →
      ∀ (correct : (Fin E.n → ℝ) →ₗ[ℝ] (Fin E.n → ℝ)),
      (∀ a, grazingTensorSlice E a = ∑ j, (correct a j) • ((T j, 0) : Slice)) →
      ∀ (z : Space3) (ξ : Fin E.n → Space3)
        (ePlus eMinus : Fin E.n → Axis → Axis → 𝓢(Space3, ℂ)),
      (∀ j, ‖ξ j‖ ≤ V * K) →
      (∀ j i l q, schwartzSeminormFamily ℝ Space3 ℂ q (ePlus j i l) ≤ S q / d) →
      (∀ j i l q, schwartzSeminormFamily ℝ Space3 ℂ q (eMinus j i l) ≤ S q / d) →
      (∀ j i l (y : Space3), ((T j).val i l (z + d • y) : ℂ) =
        (((d * Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          (grazingCarrierPhase (ξ j) (d • y) * ePlus j i l y +
            grazingCarrierPhase (-ξ j) (d • y) * eMinus j i l y)) →
      ∀ (U : Set Space3), MeasurableSet U →
      (∀ j (k : Space3), k ∈ U →
        η * (K * d ^ 2) ≤ d * ‖k - ξ j‖ ∧ η * (K * d ^ 2) ≤ d * ‖k + ξ j‖) →
      ∀ a, (∫ k in U, ScalarModel.sq (xWeight 2 (grazingTensorFourier E a)) k) ≤
        (K ^ 2 * (D / (K * d ^ 2)^m) * grazingSlotNorm a) ^ 2 := by
  obtain ⟨A₀, hA₀, column⟩ := grazingProfile_exterior_sq S hS hV 2 (m + 6)
  let s := (Fintype.card Component : ℝ)
  let A := (A₀ / η^(m+6)) * Q
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨Real.sqrt s * C * A / g, by dsimp [s]; positivity, ?_⟩
  intro c x w E T L K d hL hK hd hd₁ hScale hLoss axes count lower correct install
    z ξ ePlus eMinus carrier plus minus profile U hU sep a
  let P := K * d ^ 2
  have hP : 0 < P := zero_lt_one.trans_le hScale
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hSep : 0 < η * P := mul_pos hη hP
  have hKd : P ≤ K * d := mul_le_mul_of_nonneg_left
    (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hd₁ hd.le) hKpos.le
  have hFrac : A₀ / (d * (η * P)^(m+6)) ≤ A / P^(m+2) := by
    calc
      _ = ((A₀ / η^(m+6)) * d⁻¹) / P^(m+6) := by rw [mul_pow]; field_simp
      _ ≤ ((A₀ / η^(m+6)) * (Q * P^4)) / P^(m+6) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLoss (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [A]
        rw [show m + 6 = (m + 2) + 4 by omega, pow_add P]
        field_simp
  have cols (j : Fin E.n) (i : Component) :
      IntegrableOn (fun k => ((1 + ‖k‖ / K)^2 * ‖fourierSlice (T j, 0) k i‖)^2) U ∧
      (∫ k in U, ((1 + ‖k‖ / K)^2 * ‖fourierSlice (T j, 0) k i‖)^2) ≤ (A / P^(m+2))^2 := by
    cases i with
    | inl ab =>
      obtain ⟨i, l⟩ := ab
      change IntegrableOn (fun k => ((1 + ‖k‖ / K)^2 * ‖transform ((T j).val i l) k‖)^2) U ∧
        (∫ k in U, ((1 + ‖k‖ / K)^2 * ‖transform ((T j).val i l) k‖)^2) ≤ _
      simp_rw [← transformSchwartz_apply]
      obtain ⟨hi, hs⟩ := column hd hKpos (hScale.trans hKd) hSep ((T j).val i l)
        (ePlus j i l) (eMinus j i l) z (ξ j) (carrier j) (plus j i l) (minus j i l)
        (profile j i l) U hU (fun k hk => sep j k hk)
      exact ⟨hi, hs.trans (pow_le_pow_left₀ (by positivity) hFrac 2)⟩
    | inr i =>
      change IntegrableOn (fun k => ((1 + ‖k‖ / K)^2 * ‖transform (0 : Test) k‖)^2) U ∧
        (∫ k in U, ((1 + ‖k‖ / K)^2 * ‖transform (0 : Test) k‖)^2) ≤ _
      simp only [← transformSchwartz_apply, map_zero, zero_apply, norm_zero, mul_zero,
        zero_pow (by decide : 2 ≠ 0), integrableOn_zero, integral_zero, true_and, sq_nonneg]
  have he : grazingTensorFourier E a = rawTensorFourier T (correct a) := by
    rw [grazingTensorFourier, install]
    rfl
  have ha : grazingSlotNorm (correct a) ≤ grazingSlotNorm a / g := by
    apply (le_div_iff₀ hg).2
    simpa only [mul_comm _ g, ← he, grazingTensorFourier_norm E hL hKpos axes] using lower (correct a)
  have hCountTail : (E.n : ℝ) * (A / P^(m+2))^2 ≤ (C * A / P^m)^2 := by
    have hPow : P^3 ≤ P^4 := by nlinarith only [mul_le_mul_of_nonneg_left hScale (pow_nonneg hP.le 3)]
    calc
      _ ≤ (C^2 * P^3) * (A / P^(m+2))^2 := mul_le_mul_of_nonneg_right count (sq_nonneg _)
      _ ≤ (C^2 * P^4) * (A / P^(m+2))^2 := by gcongr
      _ = _ := by rw [pow_add]; field_simp
  rw [he]
  calc
    _ ≤ K^4 * (grazingSlotNorm (correct a)^2 * (s * ((E.n : ℝ) * (A / P^(m+2))^2))) :=
      grazingRawTensorFourier_exterior T (correct a) hK cols
    _ ≤ K^4 * ((grazingSlotNorm a / g)^2 * (s * (C * A / P^m)^2)) := by
      have hc : 0 ≤ grazingSlotNorm (correct a) := Real.sqrt_nonneg _
      gcongr
    _ = _ := by
      change _ = (K^2 * ((Real.sqrt s * C * A / g) / P^m) * grazingSlotNorm a)^2
      simp only [mul_pow, div_pow, Real.sq_sqrt (by dsimp [s]; positivity : 0 ≤ s)]
      ring

end QG.Scalar.Laboratory.NativePilotAdmission
