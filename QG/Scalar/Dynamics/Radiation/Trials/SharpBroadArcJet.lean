import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcPrice
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftRemainder
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice

/-! The second-order opening arc at an annular leading label. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open private middle_norm_of_ae from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

theorem broad_soft_jet {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp} (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hx : BroadEntry c L b x)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) (hL : Tendsto L atTop atTop)
    {u : Amp} (hu : Annular u)
    (hfirst : MiddleInput (fun n => (1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ) * (b n)^2)
      (fun n => x n - b n • u)) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (I : Finset ℕ),
      (∀ i, i ∈ I ↔ Nat.sqrt (w.d+i) % 2 = z.toNat ∧
        (L n)^(98/100 : ℝ) ≤ r (w.d+i) ∧ r (w.d+i) ≤ (L n)^32) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        normAmp (weightAmp (labelWeight m)
          (f n t - x n - (b n)^2 • (t • ((L n)⁻¹ • middleSpeed C w I hl hu.1)))) ≤
          K * ((b n)^2 * (((1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ))^2 * |b n|)) := by
  obtain ⟨A, hA, hSize⟩ := hx.input.size m
  have huInput := broad_input_annular hu b
  obtain ⟨B, hB, huSize⟩ := huInput.size m
  obtain ⟨K₁, hK₁, hDrift⟩ := broad_soft_first h hw hδ ha hx hsmall hm hL
  obtain ⟨K₂, hK₂, hErr⟩ := hfirst.size 2
  refine ⟨(2*A+B)*(K₁+K₂), by positivity, ?_⟩
  filter_upwards [broad_soft_arc h hw hδ ha hx hsmall hm, hL.eventually (broad_soft_remainder C hw m),
    h.growth m, hSize, huSize, hDrift, hErr]
    with n ⟨hl, I, hMembers, hMotion⟩ hRemainder hGrowth hSize huSize hDrift hErr
  let S := (1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ)
  let D := (2*A+B)*|b n|
  let e := (K₁+K₂)*(S*(b n)^2)
  let p := b n • u
  have hp : Amplitude p := huInput.valid n
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have he : 0 ≤ e := by dsimp only [e, S]; positivity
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
  refine ⟨hl, I, hMembers, ?_⟩
  intro t ht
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
    _ = _ := by dsimp only [D, e, S]; ring

end QG.Scalar.Dynamics.Radiation
