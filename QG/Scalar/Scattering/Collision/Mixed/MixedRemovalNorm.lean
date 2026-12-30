import QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorBudget

/-! Exact averaging of the active-pair weight on the fixed-total measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_profileCost profileCost_nonneg from QG.Scalar.Scattering.Collision.Mixed.MixedSpectatorBudget

/-- Integrate the active submass multiplier only after averaging over
ordered removal slots. The exact Wick prefactor is the number of ordered
pairs divided by two. The density may already include the spin sum. -/
theorem weighted_fibre_removal_le (c : Constants) {n : ℕ} {P : Four} (hP : P ∈ futureCone)
    (β γ : ℝ → ℝ) (hβ : Measurable β) (hγ : Measurable γ) {D T : ℝ} (hD : 0 ≤ D)
    (hT : c.G * invariantMass P ^ 2 / c.hbar ≤ T)
    (hprofile : ∀ s ∈ Ioc (0 : ℝ) T, |β s - γ s| ≤ D * s ^ (3/2 : ℝ))
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F)
    (hsym : ∀ (σ : Equiv.Perm (Fin (2+n))) q, F (q ∘ σ) = F q) :
    ENNReal.ofReal ((Fintype.card (Fin 2 ↪ Fin (2+n)) : ℝ) / 2) *
      (∫⁻ q, ENNReal.ofReal (profileCost c β γ (firstPairEmbedding n) q) * F q ∂occupationFibreMeasure n P) ≤
      ENNReal.ofReal (D * (c.G * invariantMass P ^ 2 / c.hbar) ^ (5/2 : ℝ)) *
        ∫⁻ q, F q ∂occupationFibreMeasure n P := by
  let E := Fin 2 ↪ Fin (2+n)
  let ν := occupationFibreMeasure n P
  let a₀ := firstPairEmbedding n
  let t := c.G * invariantMass P ^ 2 / c.hbar
  let w (a : E) (q : Shell (2+n)) := profileCost c β γ a q
  let G (a : E) (q : Shell (2+n)) := ENNReal.ofReal (w a q) * F q
  have hG (a : E) : Measurable (G a) := ((measurable_profileCost c hβ hγ a).ennreal_ofReal).mul hF
  have hweight (a : E) : (∫⁻ q, G a q ∂ν) = ∫⁻ q, G a₀ q ∂ν := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a₀ a a₀.injective a.injective
    have he (q : Shell (2+n)) : G a₀ (q ∘ σ) = G a q := by
      simp only [G, w, profileCost, pairSubmass, hsym, Function.comp_apply, hσ]
    rw [← lintegral_occupationFibreMeasure_comp_perm hP σ (hG a₀)]
    exact lintegral_congr fun q => (he q).symm
  have haverage : (↑(Fintype.card E) : ℝ≥0∞) * (∫⁻ q, G a₀ q ∂ν) =
      ∫⁻ q, ∑ a : E, G a q ∂ν := by
    rw [lintegral_finsetSum _ (fun a _ => hG a)]
    simp only [hweight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hle : (∫⁻ q, ∑ a : E, G a q ∂ν) ≤
      2 * ENNReal.ofReal (D * t ^ (5/2 : ℝ)) * (∫⁻ q, F q ∂ν) := by
    rw [← lintegral_const_mul' _ F (ENNReal.mul_ne_top htwo ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [ae_occupationFibreMeasure_total n P] with q hq
    simp only [G, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => profileCost_nonneg c β γ a q)]
    have ht : c.G * invariantMass (total q) ^ 2 / c.hbar = t := by rw [hq]
    have hbudget := half_sum_pairSubmass_profile_le c q β γ hD (ht.trans_le hT) hprofile
    rw [ht] at hbudget
    have hbudget' : (∑ a : E, w a q) ≤ 2 * (D * t ^ (5/2 : ℝ)) := by
      dsimp only [w, profileCost]
      linarith only [hbudget]
    exact (ENNReal.ofReal_le_ofReal hbudget').trans_eq (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat])
  change ENNReal.ofReal ((Fintype.card E : ℝ) / 2) * (∫⁻ q, G a₀ q ∂ν) ≤ _
  calc
    _ = (2 : ℝ≥0∞)⁻¹ * ((↑(Fintype.card E) : ℝ≥0∞) * (∫⁻ q, G a₀ q ∂ν)) := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
      ac_rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (D * t ^ (5/2 : ℝ)) * (∫⁻ q, F q ∂ν)) := by
      rw [haverage]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) htwo, one_mul]

end QG.Scalar.Scattering
