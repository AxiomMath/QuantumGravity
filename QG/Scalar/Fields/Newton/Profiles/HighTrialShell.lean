import QG.Scalar.Fields.Newton.Readings.HighFreeBand
import QG.Scalar.Fields.Newton.Profiles.NewtonFarShell
import QG.Scalar.Fields.Newton.Profiles.NewtonFlatCost
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial

/-! The selected ordered trial on the broad energy balls, with its
two spectral roundings and the exact dyads at the moving centre. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral QG.Scalar.Dynamics.Radiation
open RadialRegistration (base)
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- The list depends only on the incident energy and scale. The same
list works for the trial and the first coordinate of its actual flat
resolution, up to any prescribed inverse power times the input size. -/
theorem high_trial_shell {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop, let d := L n * xNorm 0 (y n)^2
      L n^(99/100:ℝ)/4 ≤ d →
      let u := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let rows : ℕ → Op completedHilbert := trial.stages.rows S.design
      ∃ I : Finset ℕ, I.card ≤ 5 ∧
        (∀ i, i ∈ I ↔ d/4 ≤ c.mass*S.blocks.a*scale i ∧ c.mass*S.blocks.a*scale i ≤ 4*d) ∧
        ∃ w t g : completedHilbert.E, Graph (base c).F.energy.operator u w ∧
          Graph trial.bounds.operator u t ∧
          Graph (S.fit.flat.mult fun q => (q.1 : ℂ)) u g ∧
          ‖t - (w + ∑ i ∈ I, rows i u)‖ ≤ (L n^k)⁻¹ * D n ∧
          ‖g - (w + ∑ i ∈ I, rows i u)‖ ≤ (L n^k)⁻¹ * D n := by
  have transfer (i : ℕ) : TrialTransferUp S.core.fullSignedRealization.F.energy
      (trial.stages.rows S.design i)
      (1 * Real.sqrt ((2:ℝ)^i)) := by
    rw [one_mul]
    exact (trial.stages.support S.design i).2.mono
      (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))
  obtain ⟨B,hB,price⟩ := newton_flat_cost trial.trial
    (fun i => (trial.stages.support S.design i).1) (trial.stages.spatial S.design)
    (EinsteinStages.small c) zero_lt_one transfer (2*(k+1+1))
  let ζ := 24 * (c.mass/4800)/c.mass
  have hζ : 0 ≤ ζ := trial.bounds.price_nonneg
  filter_upwards [high_free_band hL hy h (k+1), h.1,
    hL.eventually_gt_atTop 0, hL.eventually_ge_atTop (B+ζ)] with n band hv hl hPrice
  intro d hd u rows
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hD := (norm_nonneg _).trans hv.2.2
  obtain ⟨I, hcard, hI, far⟩ := newton_far_shell trial.bounds hd₀
  obtain ⟨⟨w, hw, hOff⟩, a, ha, hInv⟩ := band hd
  let w₀ : completedHilbert.E := w
  let t := w₀ + ∑' i, rows i u
  let r := w₀ + ∑ i ∈ I, rows i u
  have ht : Graph trial.bounds.operator u t :=
    ⟨hw.choose,congrArg (fun z : completedHilbert.E => z + ∑' i, rows i u) hw.choose_spec⟩
  obtain ⟨g, hg, hgN⟩ := price ht ha
  rw [← trial.resolution] at hg
  let M := (L n^(k+1))⁻¹ * D n
  have htN : ‖t-r‖ ≤ ζ*M := by
    unfold t r
    rw [add_sub_add_left_eq_sub]
    exact (far hw).trans (mul_le_mul_of_nonneg_left hOff hζ)
  have hBoth : B*M+ζ*M ≤ (L n^k)⁻¹ * D n := by
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right hPrice (show 0 ≤ M by unfold M; positivity)).trans_eq ?_
    unfold M
    rw [pow_succ, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  refine ⟨I,hcard,hI,w,t,g,hw,ht,hg,htN.trans ?_,?_⟩
  · exact (le_add_of_nonneg_left (mul_nonneg hB (by unfold M; positivity))).trans hBoth
  · exact (norm_sub_le_norm_sub_add_norm_sub g t r).trans
      ((add_le_add (hgN.trans (mul_le_mul_of_nonneg_left hInv hB)) htN).trans hBoth)

end QG.Scalar.Fields
