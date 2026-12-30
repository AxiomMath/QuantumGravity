import QG.Scalar.Scattering.DatedPackets.FastShearPrice
import QG.Scalar.Scattering.LateTime.Angles.LateLabJet
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets

/-! First jets of the physical white coefficient. Polarization identifies
the coefficient even at coincident nonzero wave vectors, so the explicit
dyadic symbol bounds apply on the entire punctured chart. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson
open QG.Scalar.Evaporation.TerminalActualShearJets QG.Scalar.Evaporation.TerminalActualShearRatioJets

open private fastShear_diagonal_extract fastShear_coefficient_diagonal
  fastShear_rotate_diagonal from QG.Scalar.Scattering.DatedPackets.FastShearScale
open private trialRawEinsteinCubic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private symbolCoefficient from QG.Boson.Symbol
open private symbolCoefficient_diagonal from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearSymbol
open private legScale from QG.Boson.WhiteSymbol.Scaling

private theorem late_explicit_coefficient (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    trialEinsteinCubicCoefficient c k a = WhiteSymbol.average (symbolCoefficient c) k a := by
  let D (b : Spins 3) := trialEinsteinCubicCoefficient c k b -
    WhiteSymbol.average (symbolCoefficient c) k b
  apply sub_eq_zero.mp (show D a = 0 from ?_)
  apply fastShear_diagonal_extract k a D
  · intro σ hσ
    have h₁ := WhiteSymbol.average_invariant (trialRawEinsteinCubic c) k a σ
    have h₂ := WhiteSymbol.average_invariant (symbolCoefficient c) k a σ
    rw [hσ] at h₁ h₂
    simp only [D,trialEinsteinCubicCoefficient,h₁,h₂]
  intro f
  simp only [D,sub_mul,Finset.sum_sub_distrib,fastShear_coefficient_diagonal c k hk]
  apply sub_eq_zero.mpr
  simp only [WhiteSymbol.average,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 3)))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [fastShear_rotate_diagonal]
  exact symbolCoefficient_diagonal c (k ∘ σ) (fun j => hk (σ j)) f

theorem late_explicit_white (c : Constants) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) (a : Spins 3) :
    fastShear_uncut c k a = uncutWhiteSymbol c k a := by
  have hleg (σ : Equiv.Perm (Fin 3)) : legScale c (k ∘ σ) = legScale c k :=
    Equiv.prod_comp σ (fun j => Real.sqrt (c.hbar * ‖k j‖ / 2))
  rw [fastShear_uncut,late_explicit_coefficient c k hk]
  simp only [uncutWhiteSymbol,WhiteSymbol.average,WhiteSymbol.rotate,hleg,← Finset.mul_sum]
  ring

theorem late_white_jet (c : Constants) : ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1,
    ∀ k : Shell 3, (∀ j, ‖k j‖ ∈ Icc δ 2) → ∀ a : Spins 3,
    LateLabJet (fun l => fastShear_uncut c l a) k (C / δ^3) := by
  obtain ⟨B,hB,h₀⟩ := uncutWhiteSymbol_normalized_ratio_jet_le c (M := 2) (by norm_num) 0
  obtain ⟨A,hA,h₁⟩ := uncutWhiteSymbol_normalized_ratio_jet_le c (M := 2) (by norm_num) 1
  refine ⟨max B A,hB.trans (le_max_left _ _),?_⟩
  intro δ hδ k hk a
  have hne (j : Fin 3) := norm_pos_iff.mp (hδ.1.trans_le (hk j).1)
  have hr : (fun l => fastShear_uncut c l a) =ᶠ[𝓝 k] fun l => uncutWhiteSymbol c l a := by
    filter_upwards [eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually
      (isOpen_ne.mem_nhds (hne j))] with l hl
    exact late_explicit_white c l hl a
  refine LateLabJet.congr ⟨(uncutWhiteSymbol_contDiffAt c a hne).of_le (by simp),?_,?_⟩ hr
  · have hb : ‖uncutWhiteSymbol c k a‖ ≤ B * δ⁻¹ ^ 2 := by
      simpa only [QG.Scalar.Evaporation.TerminalOuterSymbolBudget.directionalJet,id_eq,pow_zero,mul_one] using h₀ δ hδ.1 hδ.2 k hk 0 a
    rw [div_eq_mul_inv,← inv_pow]
    exact hb.trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ ((one_le_inv₀ hδ.1).mpr hδ.2) (by decide : 2 ≤ 3))
      (by positivity) (by positivity))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [hδ.1])
  intro u
  rw [div_eq_mul_inv,← inv_pow]
  exact (show ‖fderiv ℝ (fun l => uncutWhiteSymbol c l a) k u‖ ≤ A * δ⁻¹ ^ 3 * ‖u‖ by
    simpa only [QG.Scalar.Evaporation.TerminalOuterSymbolBudget.directionalJet,id_eq,pow_one] using h₁ δ hδ.1 hδ.2 k hk u a).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity [hδ.1])) (norm_nonneg _))

end QG.Scalar.Scattering
