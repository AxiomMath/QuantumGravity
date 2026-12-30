import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSplitSum

/-! Select the tolerance before all smooth weights, labels and marks.
Normalize by the largest of the three packet bounds so that the
choice only uses the incident frequency and the requested order. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 1000000

open private timeKernel_width_sq from QG.Scalar.Fields.Flight.Time.FlightFrameTimeDominated

def FlightFrameTimeBudget (p j m : ℕ) (ρ : ℝ → ℝ) (S D : ℝ) : Prop :=
  2 ≤ S ∧ 0 ≤ D ∧ ∀ s ≥ S, ρ s ∈ Ioc 0 1 ∧
    ∀ {A : ℝ}, 1 ≤ A → ∀ J : Space3 → ℂ,
    (∀ ξ, ‖J ξ‖ ≤ A * s^36 / (1+‖ξ‖)^4) →
    (∀ ξ, ‖J ξ‖ ≤ A * (1+‖ξ‖)^p * (ρ s + (s⁻¹)^(2*(j+1)))) →
    (∀ ξ, 2 ≤ flightFrameTimeWidth ξ →
      ‖J ξ‖ ≤ A * s^36 * flightFrameTimeWidth ξ * (ρ s + ((flightFrameTimeWidth ξ)⁻¹)^m)) →
    ‖∫ ξ, J ξ‖ ≤ A * D * (s⁻¹)^j

theorem flight_frame_time_budget (p j : ℕ) :
    ∃ m ρ S D, FlightFrameTimeBudget p j m ρ S D := by
  obtain ⟨m,select⟩ := flight_frame_time_split_sum p 1 36 j
  obtain ⟨D,hD,S,hS,sum⟩ := select (A := 1) zero_le_one (L := 2) le_rfl
  have hs₀ (s) (hs : S ≤ s) : 0 < s := zero_lt_two.trans_le (hS.trans hs)
  choose! ρ hρ test using fun s hs =>
    sum s hs (s^36) (Even.pow_nonneg (by decide : Even 36) _) ((s⁻¹)^j)
      (pow_pos (inv_pos.mpr (hs₀ s hs)) _)
  refine ⟨m,ρ,S,D+1,hS,by positivity,fun s hs => ⟨hρ s hs,?_⟩⟩
  intro A hA J global low high
  have ha := zero_lt_one.trans_le hA
  have hs' := hs₀ s hs
  have hρ₀ := (hρ s hs).1
  let v := fun ξ => (A:ℂ)⁻¹ * J ξ
  have reduce (ξ : Space3) {L : ℝ} (h : ‖J ξ‖ ≤ A * L) : ‖v ξ‖ ≤ L := by
    dsimp only [v]
    rw [norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg ha.le,inv_mul_le_iff₀ ha]
    exact h
  have g (ξ) : ‖v ξ‖ ≤ s^36/(1+‖ξ‖)^4 := reduce ξ (by rw [← mul_div_assoc]; exact global ξ)
  have lo (ξ) : ‖v ξ‖ ≤ 1*(1+‖ξ‖)^p * (ρ s + (s⁻¹)^(2*(j+1))) :=
    reduce ξ (by rw [one_mul,← mul_assoc]; exact low ξ)
  have hi (ξ) (hξ : 2 ≤ flightFrameTimeWidth ξ) :
      ‖v ξ‖ ≤ 1*(1+‖ξ‖)^1 * s^36 * (ρ s + ((flightFrameTimeWidth ξ)⁻¹)^m) := by
    have hW := flightFrameTimeWidth.one ξ
    have hle : flightFrameTimeWidth ξ ≤ 1+‖ξ‖ :=
      (le_self_pow₀ hW (by decide : 2 ≠ 0)).trans (timeKernel_width_sq ξ).2
    apply reduce
    refine (high ξ hξ).trans ?_
    rw [pow_one,one_mul,mul_comm (1+‖ξ‖),← mul_assoc A,← mul_assoc A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (add_nonneg hρ₀.le (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hW)) _))
  have h := test s hs v g lo hi
  dsimp only [v] at h
  rw [integral_const_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,
    inv_mul_le_iff₀ ha] at h
  exact h.trans_eq (by ring)

end QG.Scalar.Fields
