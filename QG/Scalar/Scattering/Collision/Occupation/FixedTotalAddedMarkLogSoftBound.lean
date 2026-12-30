import QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogEnvelope
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedIntegrable

/-! A square-integrable majorant for each lifted added-mark derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
open private invariantMass_total_shellAt from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private restSoftEnergy_shellAt soft_log_power_bound envelope_at_scaled_energy
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedSoftEnvelope
open private phaseTwo_mass_ne_top from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedPairing

theorem addedMarkRelativeLogSlot_softBound (A : CollisionData) (c : Constants)
    (order : ℕ) (hA : A.Rs ≤ 1/2) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    FixedTotalMarkedSoftBound (fun pq => addedMarkRelativeLogSlot A c order pq.1 pq.2 a i j) a := by
  intro L hL
  obtain ⟨B, hB, b, hbound⟩ := exists_addedMarkRelativeLogSlot_envelopes A c order hA
  obtain ⟨J, hJ, hlog⟩ := soft_log_power_bound c.vertex (vertex_pos c) b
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
  change ‖addedMarkRelativeLogSlot A c order u v a i j‖ ≤ _
  by_cases hw : addedMarkRelativeLogSlot A c order u v a i j = 0
  · rw [hw, norm_zero]
    exact mul_nonneg (by unfold C; positivity) (nonneg_fixedTotalMarkedSoftEnvelope a (p,q))
  obtain ⟨⟨hz, hslo, hshi⟩, hb⟩ := (hbound u v a i j hu huv).1 hw
  change c.vertex * m ≤ A.Rs at hz
  have hz₁ : c.vertex * m < 1 := (hz.trans hA).trans_lt (by norm_num)
  have hρ : markedRho u v a = ε / m := markedRho_eq_restSoftEnergy u v a
  rw [hρ] at hslo hshi
  have hlow : m * (c.vertex * m)^6 ≤ ε := by
    simpa only [mul_comm m] using (le_div_iff₀ hm).mp hslo
  have hε : 0 < ε := (mul_pos hm (pow_pos (mul_pos (vertex_pos c) hm) 6)).trans_le hlow
  have hup : ε ≤ m := ((div_le_iff₀ hm).mp hshi).trans
    (mul_le_of_le_one_left hm.le (pow_le_one₀ (mul_pos (vertex_pos c) hm).le hz₁.le))
  have hε₀ : ε₀ ∈ Ioc (0 : ℝ) 1 := by
    rw [hε_eq] at hε
    rw [hε_eq, hm_eq] at hup
    exact ⟨pos_of_mul_pos_right hε ht.le, ((mul_le_mul_iff_right₀ ht).mp hup).trans hm₀⟩
  have hlog_eq : |Real.log (c.vertex * m)| = Real.log (1 / (c.vertex * m)) := by
    rw [one_div, Real.log_inv, abs_of_neg (Real.log_neg (mul_pos (vertex_pos c) hm) hz₁)]
  change ‖addedMarkRelativeLogSlot A c order u v a i j‖ ≤
    B * m^3 * (1 + |Real.log (c.vertex * m)|)^b / ε at hb
  rw [hlog_eq] at hb
  calc
    _ ≤ B * m^3 * (1 + Real.log (1 / (c.vertex * m)))^b / ε := hb
    _ ≤ B * (J * ε^(-(3/4) : ℝ)) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hlog m ε hm hz₁.le hlow) hB
    _ ≤ C * fixedTotalMarkedSoftEnvelope a (p,q) := by
      rw [hε_eq, ← mul_assoc]
      unfold C
      rw [mul_assoc (B * J)]
      exact mul_le_mul_of_nonneg_left (envelope_at_scaled_energy hε₀ hL hLP) (mul_nonneg hB hJ)

local notation "RestSector" n => fixedTotalOccupation n (1,0) unitOccupationTotal_future
local notation "μ[" n "]" => fixedTotalSpectatorMeasure 0 1 n (1,0)

theorem integrable_fixedTotalMarkedEnvelope_waveProduct
    (a : Fin 3) (n : ℕ) (l : Spins (2+(0+n))) (r : Spins (2+(1+n)))
    (u : RestSector (0+n)) (v : RestSector (1+n)) :
    Integrable (fun z : SpectatorShells 0 1 n =>
      ‖fixedTotalOccupationWave v z.2 r‖ *
        fixedTotalMarkedSoftEnvelope a (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2) *
        ‖fixedTotalOccupationWave u z.1 l‖) (μ[n]) := by
  let U (z : SpectatorShells 0 1 n) := fixedTotalOccupationWave u z.1 l
  let V (z : SpectatorShells 0 1 n) := fixedTotalOccupationWave v z.2 r
  let E (z : SpectatorShells 0 1 n) := fixedTotalMarkedSoftEnvelope a
    (spectatorActiveShell 0 n z.1, spectatorActiveShell 1 n z.2)
  let W (z : SpectatorShells 0 1 n) := ENNReal.ofReal (E z) * ‖U z‖ₑ
  have hU : Measurable U := (measurable_fixedTotalOccupationWave u l).comp measurable_fst
  have hV : Measurable V := (measurable_fixedTotalOccupationWave v r).comp measurable_snd
  have hE : Measurable E := (measurable_fixedTotalMarkedSoftEnvelope a).comp
    (((measurable_spectatorActiveShell 0 n).comp measurable_fst).prodMk
      ((measurable_spectatorActiveShell 1 n).comp measurable_snd))
  have hE₀ (z) : 0 ≤ E z := nonneg_fixedTotalMarkedSoftEnvelope _ _
  have hW : Measurable W := hE.ennreal_ofReal.mul hU.enorm
  refine ⟨((hV.norm.mul hE).mul hU.norm).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  change (∫⁻ z, ‖‖V z‖ * E z * ‖U z‖‖ₑ ∂μ[n]) < ⊤
  have he (z) : ‖‖V z‖ * E z * ‖U z‖‖ₑ = W z * ‖V z‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (hE₀ z)) (norm_nonneg _)),
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (hE₀ z)),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    unfold W
    ac_rfl
  simp_rw [he]
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ[n]) h2 hW.aemeasurable hV.enorm.aemeasurable).trans_lt ?_
  obtain ⟨C, hC, hmoments⟩ := exists_fixedTotalMarkedEnvelope_moments
  have hW₂ : (∫⁻ z, W z ^ (2 : ℝ) ∂μ[n]) ≠ ⊤ := by
    simp only [ENNReal.rpow_two, W, mul_pow, ← ENNReal.ofReal_pow (hE₀ _)]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hmoments a n u v l r).1
  have hV₂ : (∫⁻ z, ‖V z‖ₑ ^ (2 : ℝ) ∂μ[n]) ≠ ⊤ := by
    simp only [ENNReal.rpow_two, V]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top phaseTwo_mass_ne_top ENNReal.ofReal_ne_top)
      (hmoments a n u v l r).2.2
  exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW₂).lt_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV₂).lt_top

end QG.Scalar.Scattering
