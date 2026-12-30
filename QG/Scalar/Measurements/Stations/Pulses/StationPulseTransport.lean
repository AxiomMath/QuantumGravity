import QG.Scalar.Measurements.Stations.Pulses.StationPulseRank
import QG.Scalar.Measurements.Stations.Pulses.StationPulseSecond
import QG.Scalar.Measurements.Stations.Pulses.StationPulseJetBound
import QG.Scalar.Measurements.Stations.Pulses.StationPulseCayley

/-! Dimension-independent moving frame logarithm through the second jet. -/

noncomputable section

open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {α β : Type} [Fintype α] [Fintype β]

def stationPulseTransportCost (M : ℝ) :=
  (8*M^4)^3 + (5*M^3 + M)*M^3 + ((2*M+M^3)*M + 4*M^4)

/-- On the joint finite chart use the Cayley transform of a midpoint
generator. D and E are the velocity and half the acceleration at zero.
The linear coefficient is the one in the prescribed central mean. -/
theorem stationPulseTransport_rank (A B D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) (hB : symplecticAdjoint B * B = 1)
    (hd : symplecticAdjoint A * D + symplecticAdjoint D * A = 0)
    (he : symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0)
    {M ω : ℝ} (hM : 1 ≤ M) (hω : 0 ≤ ω) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M)
    (hD : ‖D‖ ≤ M*ω) (hE : ‖E‖ ≤ M*ω^2) (s : ℝ) :
    let ρ := ω * |s|
    M*ρ ≤ 1 → 8*M^3*(M*ρ) ≤ 1/2 →
    ‖B-A‖ ≤ M*ρ → ‖B-A-s • D‖ ≤ M*ρ^2 →
    ‖B-A-(s • D + s^2 • E)‖ ≤ M*ρ^3 →
    let K₀ := stationPulseJet A D
    let K₁ := stationPulseJet A E + stationPulseBend A D
    symplecticAdjoint K₀ = -K₀ ∧ symplecticAdjoint K₁ = -K₁ ∧
    K₀ * A = D ∧ K₁ * A + (1/2:ℝ) • (K₀ * D) = E ∧
    ‖K₀‖ ≤ (2*M+M^3)*M*ω ∧ ‖K₁‖ ≤ ((2*M+M^3)*M + 2*M^4)*ω^2 ∧
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ NormedSpace.exp L * A = B ∧
        L.rank ≤ 3 * Fintype.card (AxisIndex β) ∧
        ‖L - (s • K₀ + s^2 • K₁)‖ ≤ stationPulseTransportCost M * ρ^3 := by
  intro ρ hs hsmall hΔ h₁ h₂ K₀ K₁
  let R := (1/2:ℝ) • (A+B)
  let Δ := B-A
  let K := stationPulseMidGenerator R Δ
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hρ : 0 ≤ ρ := mul_nonneg hω (abs_nonneg _)
  have hR : ‖R‖ ≤ M := by
    simp only [R,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [ha,hb,norm_add_le A B]
  have hClose := hΔ.trans hs
  obtain ⟨hgram,hK,hjet⟩ :=
    stationPulseMidBound R Δ (stationPulseMidpoint A B hA hB).1 hM hR hClose
  have hK' : ‖K‖ ≤ 8*M^3*(M*ρ) :=
    hK.trans (mul_le_mul_of_nonneg_left hΔ (by positivity))
  obtain ⟨L,hL,hlog,hRank,hmove⟩ := stationPulseCayley_rank A B hA hB hgram (hK'.trans hsmall)
  have h₀ := stationPulseJet_tangent A D hA hd
  have hsec := stationPulseSecond A D E hA hd he
  refine ⟨h₀.1,hsec.1,h₀.2,hsec.2,?_,?_,L,hL,hmove,
    hRank.trans (stationPulseRank R Δ Δ).2.2,?_⟩
  · refine (stationPulseJet_bound A D).trans ?_
    rw [mul_assoc (2*M + M^3)]
    gcongr
  · calc
      ‖K₁‖ ≤ ‖stationPulseJet A E‖ + ‖stationPulseBend A D‖ := norm_add_le _ _
      _ ≤ (2*‖A‖ + ‖A‖^3)*‖E‖ + 2*‖A‖^2*‖D‖^2 :=
        add_le_add (stationPulseJet_bound A E) (stationPulseBend_bound A D)
      _ ≤ (2*M + M^3)*(M*ω^2) + 2*M^2*(M*ω)^2 := by gcongr
      _ = _ := by ring
  · have hsd : ‖s • D‖ ≤ M*ρ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hD (abs_nonneg s)).trans_eq (by dsimp only [ρ]; ring)
    have hbend := stationPulseBend_change A Δ (s • D)
    rw [stationPulseBend_smul] at hbend
    have hΔ' : ‖Δ‖ ≤ M*ρ := hΔ
    have h₁' : ‖Δ - s • D‖ ≤ M*ρ^2 := h₁
    have h₂' : ‖Δ - (s • D + s^2 • E)‖ ≤ M*ρ^3 := h₂
    let J := stationPulseJet A Δ + stationPulseBend A Δ
    have hFit : ‖J - (s • K₀ + s^2 • K₁)‖ ≤
        (2*M+M^3)*(M*ρ^3) + 2*M^2*(M*ρ + M*ρ)*(M*ρ^2) := by
      have hEq : J - (s • K₀ + s^2 • K₁) =
          (stationPulseJet A Δ - (s • stationPulseJet A D + s^2 • stationPulseJet A E)) +
          (stationPulseBend A Δ - s^2 • stationPulseBend A D) := by
        dsimp only [J,K₀,K₁]
        rw [smul_add]
        abel
      rw [hEq]
      refine (norm_add_le _ _).trans ((add_le_add (stationPulseJet_fit A Δ D E s) hbend).trans ?_)
      gcongr
    have hJ : ‖K - J‖ ≤ 5*M^3*‖Δ‖^3 + M*‖Δ‖^3 :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add hjet (stationPulseBend_error A B hM ha hClose))
    calc
      _ ≤ ‖L-K‖ + (‖K-J‖ + ‖J-(s • K₀ + s^2 • K₁)‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ K _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ J _))
      _ ≤ ‖K‖^3 + ((5*M^3*‖Δ‖^3 + M*‖Δ‖^3) +
            ((2*M+M^3)*(M*ρ^3) + 2*M^2*(M*ρ + M*ρ)*(M*ρ^2))) :=
        add_le_add hlog (add_le_add hJ hFit)
      _ ≤ (8*M^3*(M*ρ))^3 + ((5*M^3*(M*ρ)^3 + M*(M*ρ)^3) +
            ((2*M+M^3)*(M*ρ^3) + 2*M^2*(M*ρ + M*ρ)*(M*ρ^2))) := by gcongr
      _ = _ := by unfold stationPulseTransportCost; ring

theorem stationPulseTransport (A B D E : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : symplecticAdjoint A * A = 1) (hB : symplecticAdjoint B * B = 1)
    (hd : symplecticAdjoint A * D + symplecticAdjoint D * A = 0)
    (he : symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0)
    {M ω : ℝ} (hM : 1 ≤ M) (hω : 0 ≤ ω) (ha : ‖A‖ ≤ M) (hb : ‖B‖ ≤ M)
    (hD : ‖D‖ ≤ M*ω) (hE : ‖E‖ ≤ M*ω^2) (s : ℝ) :
    let ρ := ω * |s|
    M*ρ ≤ 1 → 8*M^3*(M*ρ) ≤ 1/2 →
    ‖B-A‖ ≤ M*ρ → ‖B-A-s • D‖ ≤ M*ρ^2 →
    ‖B-A-(s • D + s^2 • E)‖ ≤ M*ρ^3 →
    let K₀ := stationPulseJet A D
    let K₁ := stationPulseJet A E + stationPulseBend A D
    symplecticAdjoint K₀ = -K₀ ∧ symplecticAdjoint K₁ = -K₁ ∧
    K₀ * A = D ∧ K₁ * A + (1/2:ℝ) • (K₀ * D) = E ∧
    ‖K₀‖ ≤ (2*M+M^3)*M*ω ∧ ‖K₁‖ ≤ ((2*M+M^3)*M + 2*M^4)*ω^2 ∧
    ∃ L : Matrix (AxisIndex α) (AxisIndex α) ℝ,
      symplecticAdjoint L = -L ∧ NormedSpace.exp L * A = B ∧
        ‖L - (s • K₀ + s^2 • K₁)‖ ≤ stationPulseTransportCost M * ρ^3 := by
  intro ρ hs hsmall hΔ h₁ h₂ K₀ K₁
  obtain ⟨h₀,h₁',h₀A,h₁A,b₀,b₁,L,hL,hmove,_,hlog⟩ :=
    stationPulseTransport_rank A B D E hA hB hd he hM hω ha hb hD hE s hs hsmall hΔ h₁ h₂
  exact ⟨h₀,h₁',h₀A,h₁A,b₀,b₁,L,hL,hmove,hlog⟩

end QG.Scalar.Measurements.Stations
