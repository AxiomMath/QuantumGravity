import QG.Boson.PlaneSquare
import QG.Boson.LegActions

/-! Exterior-tail control of the pairing with the reflected grazing carrier. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson Set MeasureTheory
open scoped ComplexConjugate ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem pilotGrazingMate (f : Amp) (hf : Amplitude f) (ξ : Space3)
    {d ε : ℝ} (_hd : 0 < d) (hξ : d ≤ ‖ξ‖) (hε : 0 ≤ ε)
    (h : ∀ a, (∫ u in {u : Space3 | d ≤ ‖u-ξ‖}, ‖f u a‖^2) ≤ ε^2) :
    ‖pairAmp f (realMate f)‖ ≤ 2 * Fintype.card Component * normAmp f * ε := by
  let E : Set Space3 := {u | d ≤ ‖u-ξ‖}
  have hE : MeasurableSet E := isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
    |>.measurableSet
  have hCover (u : Space3) (hu : u ∉ E) : -u ∈ E := by
    change ¬ d ≤ ‖u-ξ‖ at hu
    change d ≤ ‖-u-ξ‖
    by_contra! hv
    have hSum : 2 * ‖ξ‖ ≤ ‖u-ξ‖ + ‖-u-ξ‖ := by
      calc
        _ = ‖(2 : ℝ) • ξ‖ := by rw [norm_smul]; norm_num
        _ = ‖(u-ξ) + (-u-ξ)‖ := by
          rw [two_smul, show (u-ξ) + (-u-ξ) = -(ξ+ξ) by abel, norm_neg]
        _ ≤ _ := norm_add_le _ _
    linarith only [hSum, lt_of_not_ge hu, hv, hξ]
  have hNeg : MeasurePreserving (fun u : Space3 => -u) volume volume :=
    Measure.measurePreserving_neg volume
  have hNormAmp : 0 ≤ normAmp f := Real.sqrt_nonneg _
  have hComponent (a : Component) :
      (∫ u, ‖f u a‖ * ‖f (-u) a‖) ≤ 2 * normAmp f * ε := by
    let F (u : Space3) := ‖f u a‖ * ‖f (-u) a‖
    have hf₁ : MemLp (fun u => ‖f u a‖) 2 volume := (hf.1 a).norm
    have hf₂ : MemLp (fun u => ‖f (-u) a‖) 2 volume := hf₁.comp_measurePreserving hNeg
    have hF : Integrable F volume := hf₁.integrable_mul hf₂
    have hFref (u : Space3) : F (-u) = F u := by simp [F, mul_comm]
    have hFr : Integrable (fun u : Space3 => Eᶜ.indicator F (-u)) volume :=
      hNeg.integrable_comp_of_integrable (hF.indicator hE.compl)
    have hComp : (∫ u in Eᶜ, F u) ≤ ∫ u in E, F u := by
      calc
        _ = ∫ u, Eᶜ.indicator F u := (integral_indicator hE.compl).symm
        _ = ∫ u : Space3, Eᶜ.indicator F (-u) := (integral_neg_eq_self _ volume).symm
        _ ≤ ∫ u, E.indicator F u := by
          apply integral_mono hFr (hF.indicator hE)
          intro u
          change Eᶜ.indicator F (-u) ≤ E.indicator F u
          by_cases hu : -u ∈ Eᶜ
          · have hu' : u ∈ E := by simpa only [neg_neg] using hCover (-u) hu
            rw [indicator_of_mem hu, indicator_of_mem hu', hFref]
          · rw [indicator_of_notMem hu]
            exact indicator_nonneg (fun v _ => mul_nonneg (norm_nonneg (f v a))
              (norm_nonneg (f (-v) a))) _
        _ = _ := integral_indicator hE
    have hf₂Sq : (∫ u in E, ‖f (-u) a‖^2) ≤ normAmp f ^ 2 := by
      calc
        _ ≤ ∫ u, ‖f (-u) a‖^2 :=
          integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => sq_nonneg _))
            (by
              have h := hf₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
              simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h)
        _ = ∫ u, ‖f u a‖^2 := integral_neg_eq_self (fun u => ‖f u a‖^2) volume
        _ ≤ _ := component_sq_le a hf
    have hCauchy : (∫ u in E, F u) ≤
        Real.sqrt (∫ u in E, ‖f u a‖^2) * Real.sqrt (∫ u in E, ‖f (-u) a‖^2) := by
      have hp : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have h₁ : MemLp (fun u => ‖f u a‖) (ENNReal.ofReal (2 : ℝ)) (volume.restrict E) :=
        hp.symm ▸ hf₁.mono_measure Measure.restrict_le_self
      have h₂ : MemLp (fun u => ‖f (-u) a‖) (ENNReal.ofReal (2 : ℝ)) (volume.restrict E) :=
        hp.symm ▸ hf₂.mono_measure Measure.restrict_le_self
      have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ (fun u => norm_nonneg (f u a))) (ae_of_all _ (fun u => norm_nonneg (f (-u) a))) h₁ h₂
      simpa only [F, Real.sqrt_eq_rpow, Real.rpow_two] using hCS
    have hTail : (∫ u in E, F u) ≤ ε * normAmp f := by
      have h₁ := (Real.sqrt_le_sqrt (h a)).trans_eq (Real.sqrt_sq hε)
      have h₂ := (Real.sqrt_le_sqrt hf₂Sq).trans_eq (Real.sqrt_sq hNormAmp)
      exact hCauchy.trans (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hε)
    change (∫ u, F u) ≤ _
    rw [← integral_add_compl hE hF]
    calc
      _ ≤ (∫ u in E, F u) + (∫ u in E, F u) := add_le_add le_rfl hComp
      _ ≤ ε * normAmp f + ε * normAmp f := add_le_add hTail hTail
      _ = _ := by ring
  have hIntegrable (a : Component) : Integrable (fun u => conj (f u a) * realMate f u a) volume :=
    (hf.1 a).star.integrable_mul ((mate_valid hf).1 a)
  unfold pairAmp
  rw [integral_finsetSum _ (fun a _ => hIntegrable a)]
  calc
    _ ≤ ∑ a, ‖∫ u, conj (f u a) * realMate f u a‖ := norm_sum_le _ _
    _ ≤ ∑ a, ∫ u, ‖f u a‖ * ‖f (-u) a‖ := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [norm_mul, realMate, Complex.norm_conj] using
        norm_integral_le_integral_norm (fun u => conj (f u a) * realMate f u a)
    _ ≤ ∑ _a : Component, 2 * normAmp f * ε := Finset.sum_le_sum fun a _ => hComponent a
    _ = _ := by simp; ring

end QG.Scalar.Measurements.Stations
