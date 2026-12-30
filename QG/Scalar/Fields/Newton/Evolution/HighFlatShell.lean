import QG.Scalar.Fields.Newton.Profiles.HighPulseGraph
import QG.Scalar.Fields.Newton.Profiles.HighTrialShell

/-! The five actual ordered rows on the pulsed input, including both
spectral roundings, for the broad energy balls. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open RadialRegistration (base before)
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- The fitted graph acts on the pulse. The reference free generator
and every member of the short list act on the original lab column. -/
theorem high_flat_shell {σ : Comparison completedHilbert} {pack : Packets (before c σ)}
    {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (hI : BroadIntervals c R₀.d.windows L y) (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      L n^(99/100:ℝ)/4 ≤ d →
      let u : (before c σ).H.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let rows : ℕ → Op completedHilbert := trial.stages.rows S.design
      ∃ I : Finset ℕ, I.card ≤ 5 ∧
        (∀ i, i ∈ I ↔ d/4 ≤ c.mass*S.blocks.a*scale i ∧ c.mass*S.blocks.a*scale i ≤ 4*d) ∧
        ‖R₀.pulse.apply u - u‖ ≤ (L n^(k+1))⁻¹ * D n ∧
        ∃ w g : completedHilbert.E, Graph (base c).F.energy.operator u w ∧
          Graph (R₀.upper.fit.flat.mult fun q => (q.1 : ℂ)) (R₀.pulse.apply u) g ∧
          ‖g - (w + ∑ i ∈ I, rows i u)‖ ≤ (L n^k)⁻¹ * D n := by
  filter_upwards [high_trial_shell S trial hL hy h (k+1),
    high_pulse_graph R₀ hL hy hI h (k+1), hL.eventually_ge_atTop 2] with n raw pulse hl
  intro d hd u rows
  obtain ⟨I, card, mem, w, _, q, hw, _, hq, _, hqN⟩ := raw hd
  obtain ⟨close, t, ht, htN⟩ := pulse
  rw [← hFlat] at hq
  let E := R₀.upper.fit.flat.mult fun p => (p.1:ℂ)
  let t₀ : completedHilbert.E := t
  have hSum : Graph E (R₀.pulse.apply u - u + u) (t₀+q) :=
    graphMem.mpr (E.graph.add_mem (graphMem.mp ht) (graphMem.mp hq))
  rw [sub_add_cancel] at hSum
  refine ⟨I,card,mem,close,w,t₀+q,hw,hSum,?_⟩
  have hl₀ : 0 < L n := by linarith
  rw [add_sub_assoc]
  refine (norm_add_le _ _).trans ((add_le_add htN hqN).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right hl ((norm_nonneg _).trans htN)).trans_eq ?_
  rw [pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hl₀.ne', one_mul]

end QG.Scalar.Fields
