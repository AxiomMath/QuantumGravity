import QG.Scalar.Laboratory.Communication.Probes.ListSpatial
import QG.Scalar.Laboratory.Communication.Probes.SignedMultiplier

/-! Keep both smoothing multipliers at the total signed arguments. At
fixed width the whole expression has a product majorant independent
of centre and cutoff. Beyond width two its constant is uniform. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

def listEnvelope (R : Smoothing) (a : Fin m → Bool) (ρ : ℝ) (q : Shell m) : ℝ :=
  ‖labSplitTimeFactor R ρ (signedFrequency a q)‖ *
    radialTail (ρ • signedVector a q) * ∏ i, logTail (q i)

theorem listEnvelope_le (R : Smoothing) (a : Fin m → Bool) {ρ : ℝ} (hρ : 0 < ρ) (q : Shell m) :
    listEnvelope R a ρ q ≤ ∏ i, logTail (q i) := by
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => (logTail_pos _).le) ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (radialTail_le_one _)).trans
    (labSplitTimeFactor_norm_le_one R hρ _)

variable {F : ℕ → Shell m → ℂ} {L : Shell m → ℂ}

theorem ListControl.average (h : ListControl a F) (R : Smoothing) :
    ∃ C ≥ (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ r n q, ‖signedAverage R a (F n) ρ r q‖ ≤
      C * (max 1 ρ⁻¹)^5 * listEnvelope R a ρ q := by
  obtain ⟨B,hB,hF⟩ := h.estimate
  obtain ⟨D,hD,hR⟩ := center_tail R
  refine ⟨B * D, mul_nonneg hB hD, ?_⟩
  intro ρ hρ r n q
  let t := ‖labSplitTimeFactor R ρ (signedFrequency a q)‖
  let z := signedVector a q
  let l := ∏ i, logTail (q i)
  have ht : 0 ≤ t := norm_nonneg _
  have hl : 0 ≤ l := Finset.prod_nonneg fun _ _ => (logTail_pos _).le
  rw [signedAverage, norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hF n q) (by positivity)).trans ?_
  calc
    _ = t * B * l * (‖labSplitCenterFactor R ρ r z‖ * (1 + ‖z‖)^5) := by
      unfold t z l
      ring
    _ ≤ t * B * l * (D * (max 1 ρ⁻¹)^5 * radialTail (ρ • z)) :=
      mul_le_mul_of_nonneg_left (hR ρ hρ r z) (by positivity)
    _ = _ := by unfold listEnvelope t z l; ring

theorem ListControl.large (h : ListControl a F) (R : Smoothing)
    (hL : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q))) :
    Measurable L ∧ ∃ C ≥ (0 : ℝ), ∀ ρ ≥ (2 : ℝ), ∀ r q,
      ‖signedAverage R a L ρ r q‖ ≤ C * listEnvelope R a ρ q := by
  obtain ⟨C,hC,hF⟩ := h.average R
  refine ⟨measurable_of_tendsto_metrizable h.measurable (tendsto_pi_nhds.mpr hL), C, hC, ?_⟩
  intro ρ hρ r q
  have hρ' : 1 ≤ ρ := by linarith
  apply le_of_tendsto (signedAverage_tendsto R a hL ρ r q).norm
  refine Eventually.of_forall fun n => ?_
  simpa only [max_eq_left (inv_le_one_of_one_le₀ hρ'), one_pow, mul_one] using
    hF ρ (by linarith) r n q

end QG.Scalar.Measurements.Laboratory
