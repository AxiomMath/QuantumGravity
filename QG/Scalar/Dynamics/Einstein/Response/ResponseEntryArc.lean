import QG.Scalar.Dynamics.Einstein.Response.ResponseEntry
import QG.Scalar.Dynamics.Einstein.Response.ResponseEntryVelocity
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetPartition
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftRemainder
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcPrice
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! The quadratic response on one colour arc with a weighted linear direction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private middle_norm_of_ae from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x v : ℕ → Amp} {u : Amp} {f : ℕ → ℝ → Amp}

private theorem response_soft_jet (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hx : BroadEntry c L b x)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) (hL : Tendsto L atTop atTop)
    (hu : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u))
    (hfirst : MiddleInput (fun n => broadJetCost W L n * (b n)^2) (fun n => x n - b n • u))
    (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight m)
        (f n t - x n - (b n)^2 • (t • broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u))) ≤
        K * ((b n)^2 * ((broadJetCost W L n)^2 * |b n|)) := by
  obtain ⟨A, hA, hSize⟩ := hx.input.size m
  have hConstant : MiddleInput (fun _ => 1) (fun _ => u) := by
    refine ⟨fun _ => hu.1, fun _ => hu.2, fun m => ?_⟩
    exact ⟨normAmp (weightAmp (labelWeight m) u), Real.sqrt_nonneg _,
      .of_forall fun _ => by rw [mul_one]⟩
  have huInput : MiddleInput (fun n => |b n|) (fun n => b n • u) := by
    simpa only [mul_one] using broad_input_smul hConstant b
  obtain ⟨B, hB, huSize⟩ := huInput.size m
  obtain ⟨K₁, hK₁, hDrift⟩ := broad_soft_first h hw hδ ha hx hsmall hm hL
  obtain ⟨K₂, hK₂, hErr⟩ := hfirst.size 2
  refine ⟨(2*A+B)*(K₁+K₂), by positivity, ?_⟩
  filter_upwards [broad_soft_arc h hw hδ ha hx hsmall hm, hL.eventually (broad_soft_remainder C hw m),
    h.growth m, hSize, huSize, hDrift, hErr]
    with n ⟨hl, I, hMembers, hMotion⟩ hRemainder hGrowth hSize huSize hDrift hErr
  let S := broadJetCost W L n
  let D := (2*A+B)*|b n|
  let e := (K₁+K₂)*(S*(b n)^2)
  let p := b n • u
  have hp : Amplitude p := huInput.valid n
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have he : 0 ≤ e := by
    dsimp only [e, S, broadJetCost]
    positivity
  have hInput (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      normAmp (weightAmp (labelWeight m) (f n t + p)) ≤ D ∧
      normAmp (weightAmp (labelWeight 2) (f n t - p)) ≤ e ∧
      HasDerivAt (fun s => ampLp (weightAmp (labelWeight m) (L n • f n s)))
        (ampLp (weightAmp (labelWeight m) (middleSpeed C w I hl (h.valid n t)))) t := by
    refine ⟨?_, ?_, hMotion t ht m⟩
    · rw [weighted_amp_add]
      have hSum := normAmp_add_bound (h.weighted n t m) (huInput.weighted n m)
      calc
        _ ≤ 2*(A*|b n|) + B*|b n| := hSum.trans (add_le_add
          ((hGrowth t ht).trans (mul_le_mul_of_nonneg_left hSize (by norm_num))) huSize)
        _ = D := by dsimp only [D]; ring
    · have hSplit : f n t - p = (f n t - f n 0) + (x n - p) := by rw [h.start n]; abel
      have hDiff : Amplitude (weightAmp (labelWeight 2) (f n t - f n 0)) := by
        rw [weightAmp_sub]
        exact amplitude_sub (h.weighted n t 2) (h.weighted n 0 2)
      rw [hSplit, weighted_amp_add]
      exact (normAmp_add_bound hDiff (hfirst.weighted n 2)).trans
        (by dsimp only [e]; rw [add_mul]; exact add_le_add (hDrift t ht) hErr)
  have hBound := hRemainder hl I hD he (f n) (h.valid n) (h.weighted n) hp (huInput.weighted n) hInput
  have hIndex : I = broadJetIndices w.d z (L n) :=
    Finset.ext fun i => (hMembers i).trans (broad_jet_indices w.d z hl i).symm
  intro t ht
  rw [← hIndex, broad_jet_velocity_eq C w I hl hu.1]
  have hLine := (broad_middle_smul C w I hl hu.1 (b n)).const_smul (t/L n)
  have hScale : (t/L n) • ((b n)^2 • middleSpeed C w I hl hu.1) =
      (b n)^2 • (t • ((L n)⁻¹ • middleSpeed C w I hl hu.1)) := by
    simp only [smul_smul, div_eq_mul_inv]
    congr 1
    ring
  rw [hScale] at hLine
  have hEq := (show f n t - f n 0 =ᵐ[volume] f n t - x n by rw [h.start n]).sub hLine
  rw [← middle_norm_of_ae m hEq]
  calc
    _ ≤ S*D*e := hBound t ht
    _ = _ := by dsimp only [D, e]; ring

/-- Update the quadratic coefficient on a single signed opening arc. -/
theorem ResponseEntryJet.arc (h : ResponseEntryJet c W L b x u v)
    {t : ℝ} (hf : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hL : Tendsto L atTop atTop)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) (ht : |t| ≤ 1) :
    ResponseEntryJet c W L b (fun n => f n t) u
      (fun n => v n + t • broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u) := by
  let q (n : ℕ) := broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u
  have hq : MiddleInput (broadJetCost W L) q :=
    response_entry_velocity C hw hL (fun n => broadJetIndices w.d z (L n)) h.linear
  have hStep : MiddleInput (broadJetCost W L) (fun n => t • q n) := by
    refine broad_input_mono (broad_input_smul hq (fun _ => t)) (.of_forall fun n => ?_)
    exact mul_le_of_le_one_left (zero_le_one.trans (broad_jet_cost W L n)) ht
  have hScaled := broad_input_smul hStep (fun n => (b n)^2)
  refine ⟨h.entry.arc hw hL hf ht, h.linear, broad_input_add h.quadratic hStep, ?_⟩
  have hArcError : MiddleInput (fun n => (b n)^2 * ((broadJetCost W L n)^2 * |b n|))
      (fun n => f n t - x n - (b n)^2 • (t • q n)) := by
    refine ⟨fun n => amplitude_sub (amplitude_sub (hf.valid n t) (h.entry.input.valid n))
      (hScaled.valid n), ?_, ?_⟩
    · intro n m
      rw [weightAmp_sub, weightAmp_sub]
      exact amplitude_sub (amplitude_sub (hf.weighted n t m) (h.entry.input.weighted n m))
        (hScaled.weighted n m)
    · intro m
      obtain ⟨K, hK, hJet⟩ :=
        response_soft_jet hf hw hδ ha h.entry hsmall hm hL h.linear (h.first hsmall) m
      exact ⟨K, hK, hJet.mono fun n hn => hn t (abs_le.mp ht)⟩
  have hError :
      (fun n => f n t - (b n • u + (b n)^2 • (v n + t • q n))) =
        (fun n => (x n - (b n • u + (b n)^2 • v n)) + (f n t - x n - (b n)^2 • (t • q n))) := by
    funext n
    rw [smul_add]
    abel
  change MiddleInput _ (fun n => f n t - (b n • u + (b n)^2 • (v n + t • q n)))
  rw [hError]
  exact broad_input_add h.error hArcError

end QG.Scalar.Fields
