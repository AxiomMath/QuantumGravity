import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSum

/-! A time multiplier preserves the packet resolution and its two integral bounds. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory Set

set_option autoImplicit false

theorem flight_frame_time_packet_sum {T : ℝ} (hT : 0 < T) :
    ∃ C ≥ (0:ℝ), ∀ (f : ℝ → Space3 → ℂ) (g : ℝ → ℂ),
    (∀ t ∈ Icc 0 T, AEStronglyMeasurable (f t) volume) →
    (∀ t ∈ Icc 0 T, Integrable (fun k => (1+‖k‖)^10 * ‖f t k‖)) →
    (∀ ξ, ContinuousOn (fun t => flightFrameTimePacket (f t) ξ) (Icc 0 T)) →
    ContinuousOn g (Icc 0 T) →
    ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → (∀ t ∈ Icc 0 T, ‖g t‖ ≤ A) →
    (∀ t ∈ Icc 0 T, (∫ k, (1+‖k‖)^10 * ‖f t k‖) ≤ B) →
    let J := fun ξ => ∫ t in (0:ℝ)..T, g t * flightFrameTimePacket (f t) ξ
    Integrable J ∧
    (∫ ξ, J ξ) = (flightFrameTimeVolume : ℂ) * ∫ t in (0:ℝ)..T, g t * ∫ k, f t k ∧
    (∀ ξ, ‖J ξ‖ ≤ C * A * B / (1+‖ξ‖)^4) ∧
    ∀ {D : ℝ} {p : ℕ}, 0 ≤ D →
      (∀ t ∈ Icc 0 T, ∀ ξ, ‖flightFrameTimePacket (f t) ξ‖ ≤ D * (1+‖ξ‖)^p) →
      ∀ ξ, ‖J ξ‖ ≤ C * A * D * (1+‖ξ‖)^p := by
  obtain ⟨K, hK, hPacket⟩ := flight_frame_time_packet
  let C := T * max K 1
  have hCK : T*K ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le
  have hCT : T ≤ C := le_mul_of_one_le_right hT.le (le_max_right _ _)
  refine ⟨C, hT.le.trans hCT, ?_⟩
  intro f g hf hi hc hg A B hA hB hG hBound J
  let F (t : ℝ) (k : Space3) := g t * f t k
  have hF (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (F t) volume :=
    (hf t ht).const_mul _
  have hFNorm (t : ℝ) (k : Space3) :
      (1+‖k‖)^10 * ‖F t k‖ = ‖g t‖ * ((1+‖k‖)^10 * ‖f t k‖) := by
    dsimp only [F]
    rw [norm_mul, mul_left_comm]
  have hFInt (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun k => (1+‖k‖)^10 * ‖F t k‖) := by
    simp_rw [hFNorm]
    exact (hi t ht).const_mul _
  have hFBound (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ k, (1+‖k‖)^10 * ‖F t k‖) ≤ A*B := by
    simp_rw [hFNorm]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hBound t ht) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hG t ht) hB)
  have hPull (t : ℝ) (ξ : Space3) :
      flightFrameTimePacket (F t) ξ = g t * flightFrameTimePacket (f t) ξ := by
    unfold flightFrameTimePacket
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun k => by dsimp only [F]; ring)
  have hFCont (ξ : Space3) : ContinuousOn (fun t => flightFrameTimePacket (F t) ξ) (Icc 0 T) := by
    simp only [hPull]
    exact hg.mul (hc ξ)
  have hSum := flight_frame_time_sum hT hF hFInt hFBound hFCont
  simp only [hPull] at hSum
  simp only [F, integral_const_mul] at hSum
  have hInterval (ξ : Space3) {M : ℝ} (hM : ∀ t ∈ Icc 0 T, ‖flightFrameTimePacket (f t) ξ‖ ≤ M) :
      ‖J ξ‖ ≤ (A*M) * T := by
    have hNorm (t : ℝ) (ht : t ∈ uIoc 0 T) : ‖g t * flightFrameTimePacket (f t) ξ‖ ≤ A*M := by
      have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hT.le] using ht)
      rw [norm_mul]
      exact mul_le_mul (hG t ht') (hM t ht') (norm_nonneg _) hA
    simpa only [J, sub_zero, abs_of_pos hT] using intervalIntegral.norm_integral_le_of_norm_le_const hNorm
  refine ⟨hSum.1, hSum.2, ?_, ?_⟩
  · intro ξ
    have hM (t : ℝ) (ht : t ∈ Icc 0 T) : ‖flightFrameTimePacket (f t) ξ‖ ≤ K*B / (1+‖ξ‖)^4 :=
      ((hPacket (hf t ht) (hi t ht)).2.2 ξ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hBound t ht) hK) (by positivity))
    calc
      _ ≤ (A * (K*B / (1+‖ξ‖)^4)) * T := hInterval ξ hM
      _ = (T*K) * A * B / (1+‖ξ‖)^4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hA) hB) (by positivity)
  · intro D p hD hGrowth ξ
    calc
      _ ≤ (A * (D * (1+‖ξ‖)^p)) * T := hInterval ξ (fun t ht => hGrowth t ht ξ)
      _ = T * A * D * (1+‖ξ‖)^p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCT hA) hD) (by positivity)

end QG.Scalar.Fields
