import QG.Scalar.Dynamics.Einstein.MarkedWords.PropagatedMoment
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedMoment
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

/-! Spectral cutoffs at the original price for waves on propagated shells. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory Set ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Boson
open private energyProjection_of_shell freeTotal_eq_mass_mul mass_pos
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private response_clipped_cut_wave from QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
open private clipSpectrum from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

set_option autoImplicit false

def ResponsePropagationShell (c : Constants) (C A : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  ∃ d ≥ (1 : ℝ), d ^ (3/5 : ℝ) ≤ C*A ∧ Body.energy c k ≤ C*d ∧
    ((∃ I : Set ℝ, (responseBandSums c I k).1 ≤ C*d ^ (79/100 : ℝ) ∧
        (responseBandSums c I k).2 ≤ C*d ^ (17/20 : ℝ)) ∨
      (∃ I : Finset (Fin n), I.card ≤ 6 ∧
        Body.energy c k - (∑ i ∈ I, frequency c (k i)) ≤ C*d ^ (2/5 : ℝ)))

/-- The energy and clipped-moment cutoffs fix every wave supported on the
propagated shells, with one constant at the original dyadic price. -/
theorem response_propagated_caps {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ (j : ℕ) (v : x.H.E),
      (∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 → ResponsePropagationShell c C (r j) k) →
      x.F.energy.P (Iic (D * r j ^ (46/15 : ℝ))) v = v ∧
        (clipSpectrum S).P (Iic (D * r j ^ (23/15 : ℝ))) v = v := by
  obtain ⟨M, hM, hMoment⟩ := response_propagated_moment c hC
  let K := c.mass * C * C ^ (5/3 : ℝ)
  let D := max K M
  have hMass : 0 < c.mass := mass_pos
  have hC₀ := zero_le_one.trans hC
  refine ⟨D, hM.trans (le_max_right _ _), ?_⟩
  intro j v hSupport
  have hr := r_one_le j
  have hr₀ := zero_le_one.trans hr
  have hScaled (d : ℝ) (hd : 1 ≤ d) (hPrice : d ^ (3/5 : ℝ) ≤ C * r j) :
      d ≤ C ^ (5/3 : ℝ) * r j ^ (5/3 : ℝ) := by
    have hd₀ := zero_le_one.trans hd
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hd₀ _) hPrice (by norm_num : 0 ≤ (5/3 : ℝ))
    rw [← Real.rpow_mul hd₀, Real.mul_rpow hC₀ hr₀] at h
    norm_num at h
    exact h
  have hCaps (n : ℕ) : ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
      (freeTotal c.hbar k).1 ≤ D * r j ^ (46/15 : ℝ) ∧
        responseMomentObservable.value n k ≤ D * r j ^ (23/15 : ℝ) := by
    filter_upwards [hSupport n] with k hk hv
    obtain ⟨d, hd, hPrice, hEnergy, hType⟩ := hk hv
    constructor
    · rw [freeTotal_eq_mass_mul]
      calc
        _ ≤ c.mass * (C * d) := mul_le_mul_of_nonneg_left hEnergy hMass.le
        _ = (c.mass * C) * d := by ring
        _ ≤ K * r j ^ (5/3 : ℝ) := by
          simpa only [K, mul_assoc] using
            mul_le_mul_of_nonneg_left (hScaled d hd hPrice) (mul_nonneg hMass.le hC₀)
        _ ≤ K * r j ^ (46/15 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) (by dsimp [K]; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr₀ _)
    · exact (hMoment hr hd hPrice k hEnergy hType).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr₀ _))
  constructor
  · apply energyProjection_of_shell x measurableSet_Iic v
    intro n
    filter_upwards [hCaps n] with k hk σ hσ
    rw [hF] at hσ
    exact (hk (fun hz => hσ (congrFun hz σ))).1
  · apply S.ext
    intro n
    have hWave := response_clipped_cut_wave S hF (D * r j ^ (23/15 : ℝ)) n v
    rw [hF] at hWave
    filter_upwards [hCaps n, hWave] with k hk hw
    change S.wave n ((clipSpectrum S).P (Iic (D * r j ^ (23/15 : ℝ))) v) k =
      (if responseMomentObservable.value n k ≤ D * r j ^ (23/15 : ℝ) then S.wave n v k else 0) at hw
    rw [hw]
    by_cases hv : S.wave n v k = 0
    · simp only [hv, ite_self]
    · rw [ite_eq_left (hk hv).2]

end QG.Scalar.Fields
