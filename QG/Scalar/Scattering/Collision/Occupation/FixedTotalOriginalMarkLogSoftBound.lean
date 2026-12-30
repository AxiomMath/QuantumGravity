import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogEnvelope
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogSoftBound

/-! A square-integrable majorant for each lifted original-mark derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private invariantMass_total_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private restSoftEnergy_shellAt soft_log_power_bound envelope_at_scaled_energy
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSoftEnvelope
open private originalMarkWickLogSlot_cases from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkLogCoeff

private theorem originalMarkRelativeLogSlot_softBound (A : CollisionData) (c : Constants)
    (order : ℕ) (hA : A.ratio = ratio) (a : Fin 3) (i j : Axis) :
    FixedTotalMarkedSoftBound (fun pq => (originalMarkRelativeLogSlot A c order pq.1 pq.2 a i j : ℂ)) a := by
  intro L hL
  obtain ⟨B, hB, hbound⟩ := exists_originalMarkRelativeLogSlot_raw_envelope A c order hA
  let β := c.mass⁻¹
  have hβ : 0 < β := inv_pos.mpr (planck_pos c)
  obtain ⟨J, hJ, hlog⟩ := soft_log_power_bound β hβ 1
  let C := B * J * L^(-(3/4) : ℝ)
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro p q hp hpq hm₀ _ P hP hLP
  let t := invariantMass P
  let u := shellAt p t P
  let v := shellAt q t P
  let m := invariantMass (total u)
  let ε := restSoftEnergy (total u) (v a)
  let ε₀ := restSoftEnergy (total p) (q a)
  have ht := invariantMass_pos_of_future P hP
  have hm_eq : m = t * invariantMass (total p) := invariantMass_total_shellAt p hP
  have hm : 0 < m := hm_eq ▸ mul_pos ht (invariantMass_pos_of_future _ hp)
  have hu : total u ∈ futureCone := ordinary_total_future_of_mass_pos u hm
  have huv : total u = total v := by
    dsimp only [u, v, t]
    rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP,
      ordinary_total_momentumMap, ordinary_total_momentumMap, total_smul _ ht.le, total_smul _ ht.le, hpq]
  have hε_eq : ε = t * ε₀ := restSoftEnergy_shellAt p q a hp hP
  change ‖(originalMarkRelativeLogSlot A c order u v a i j : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hw : originalMarkRelativeLogSlot A c order u v a i j = 0
  · rw [hw, abs_zero]
    exact mul_nonneg (by unfold C; positivity) (nonneg_fixedTotalMarkedSoftEnvelope a (p,q))
  let η := m/c.mass
  have hη : 0 < η := div_pos hm (planck_pos c)
  have hηβ : η = β*m := div_eq_inv_mul _ _
  obtain ⟨hz, hslo, hshi, _⟩ := originalMarkRelativeLogSlot_closed_support A c order u v a i j hu hw
  change η ≤ 1/2 at hz
  change η^6 ≤ markedRho u v a at hslo
  change markedRho u v a ≤ η^4 at hshi
  have hz₁ : η < 1 := hz.trans_lt (by norm_num)
  have hb : |originalMarkRelativeLogSlot A c order u v a i j| ≤
      (if η ≤ 1/2 ∧ η^6 ≤ markedRho u v a ∧ markedRho u v a ≤ η^4 then
        B * m^3 * (1+|Real.log η|)/ε else 0) := hbound u v a i j hu huv
  rw [ite_eq_left ⟨hz,hslo,hshi⟩] at hb
  have hρ : markedRho u v a = ε / m := markedRho_eq_restSoftEnergy u v a
  rw [hρ] at hslo hshi
  have hlow : m * (η)^6 ≤ ε := by
    simpa only [mul_comm m] using (le_div_iff₀ hm).mp hslo
  have hε : 0 < ε := (mul_pos hm (pow_pos hη 6)).trans_le hlow
  have hup : ε ≤ m := ((div_le_iff₀ hm).mp hshi).trans
    (mul_le_of_le_one_left hm.le (pow_le_one₀ hη.le hz₁.le))
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 1 := by
    rw [hε_eq] at hε
    rw [hε_eq, hm_eq] at hup
    exact ⟨pos_of_mul_pos_right hε ht.le, ((mul_le_mul_iff_right₀ ht).mp hup).trans hm₀⟩
  have hlog_eq : |Real.log (η)| = Real.log (1 / (η)) := by
    rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg hη hz₁)]
  change |originalMarkRelativeLogSlot A c order u v a i j| ≤
    B * m^3 * (1 + |Real.log (η)|) / ε at hb
  rw [hlog_eq] at hb
  calc
    _ ≤ B * m^3 * (1 + Real.log (1 / (η))) / ε := hb
    _ ≤ B * (J * ε^(-(3/4) : ℝ)) := by
      rw [mul_assoc, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [pow_one, ← hηβ] using hlog m ε hm ((hηβ ▸ hz₁.le)) ((hηβ ▸ hlow))
    _ ≤ C * fixedTotalMarkedSoftEnvelope a (p,q) := by
      rw [hε_eq, ← mul_assoc]
      unfold C
      rw [mul_assoc (B * J)]
      exact mul_le_mul_of_nonneg_left (envelope_at_scaled_energy hε₀ hL hLP) (mul_nonneg hB hJ)


theorem originalMarkWickLogSlot_softBound (A : CollisionData) (c : Constants)
    (order : ℕ) (hA : A.ratio = ratio) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    FixedTotalMarkedSoftBound (originalMarkWickLogSlot A c order a i j) a := by
  rcases originalMarkWickLogSlot_cases A c a i j with h | ⟨d,e,h⟩
  · rw [h]
    exact fun L _ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  · rw [h]
    exact originalMarkRelativeLogSlot_softBound A c order hA a d e

end QG.Scalar.Scattering
