import QG.Scalar.Integration.LocalTests.RegisteredTensorNorm
import QG.Scalar.Integration.LocalTests.RegisteredTensorRead

/-! Exact norm after the incident cut and sharp contractivity on all
labelled one-particle inputs. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal Scattering
open Fields.ScalarConversion (lowBand closedLowBand)
open private trialScreenProject trialScreenProject_screen
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false

private theorem incident_le {a : ℝ} (ha : 0 < a) (j : ℕ) (p : Space3) (v : Fibre) :
    (∑ d, ‖incident a j p v d‖ ^ 2) ≤ ∑ d, ‖v d‖ ^ 2 := by
  by_cases hp : p ∈ lowBand a j
  · have h : p ∈ closedLowBand a j := ⟨hp.1.le, hp.2.le⟩
    refine le_trans ?_ (trialScreenProject_sum_norm_sq p (low_ne_zero ha h) v)
    refine Finset.sum_le_sum fun d _ => ?_
    simp only [incident, ite_eq_left hp]
    split
    · simp
    · exact le_rfl
  · simp only [incident, ite_eq_right hp, Pi.zero_apply, norm_zero,
      zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem outgoing_power {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) (p : Space3) :
    (∫ k : Space3, ∑ s, ‖outgoing a j u p k s‖ ^ 2) =
      ∑ d, ‖incident a j p (readOne u p) d‖ ^ 2 := by
  by_cases hp : p ∈ lowBand a j
  · have h : p ∈ closedLowBand a j := ⟨hp.1.le, hp.2.le⟩
    refine profile_isometry ha h ?_ ?_
    · simpa [Screen, incident, hp, tt, sc] using trialScreenProject_screen p (readOne u p)
    · simp [incident, hp]
  · simp [outgoing, incident, hp, profile, raw, contraction]

private theorem incident_integrable {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    Integrable (fun p : Space3 => ∑ d, ‖incident a j p (readOne u p) d‖ ^ 2) volume := by
  apply (one_mode_integral_sq u).1.mono' (incident_measurable j u)
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact incident_le ha j p (readOne u p)

/-- Fubini in the conserved total and the first daughter coordinate. -/
theorem two_mode_norm {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    ∃ h : MemLp (readTwo a j u) 2 (dm 2), ‖h.toLp (readTwo a j u)‖ ^ 2 =
      ∫ p : Space3, ∑ d, ‖incident a j p (readOne u p) d‖ ^ 2 := by
  have hi : Integrable (fun p => ∫ k, ∑ s, ‖outgoing a j u p k s‖ ^ 2) volume := by
    simp_rw [outgoing_power ha j u]
    exact incident_integrable ha j u
  obtain ⟨h, hn⟩ := two_modes_memLp (outgoing a j u) (readTwo_measurable ha j u)
    (fun p => profile_integrable ha j p _) hi
  exact ⟨h, hn.trans (integral_congr_ae (ae_of_all _ (outgoing_power ha j u)))⟩

def pair {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) : Lp ℂ 2 (dm 2) :=
  (two_mode_norm ha j u).choose.toLp (readTwo a j u)

theorem pair_read {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    ⇑(pair ha j u) =ᵐ[dm 2] readTwo a j u :=
  (two_mode_norm ha j u).choose.coeFn_toLp

theorem pair_norm_le {a : ℝ} (ha : 0 < a) (j : ℕ) (u : Lp ℂ 2 (dm 1)) :
    ‖pair ha j u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [pair, (two_mode_norm ha j u).choose_spec, ← (one_mode_integral_sq u).2]
  exact integral_mono (incident_integrable ha j u) (one_mode_integral_sq u).1
    (fun p => incident_le ha j p (readOne u p))

end QG.Scalar.Integration.RegisteredTensor
