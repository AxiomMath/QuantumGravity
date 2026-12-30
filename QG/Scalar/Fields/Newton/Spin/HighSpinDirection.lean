import QG.Scalar.Fields.Newton.Spin.NewtonSpinDirection
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

/-! Weighted bounds for the represented spin direction over a fixed range of dilations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay
open Canonical.CellRegion (bandScale)
open private spinDirection_represent spinDirectionWeight spinDirection_weighted
  from QG.Scalar.Fields.Newton.Spin.NewtonSpinDirection
open private annulus_indicator_contracts from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

set_option autoImplicit false

/-- Pull the indicated one-spin functional back through the dilation. The
pulled annulus stays between two fixed radii for all admitted dilations,
which bounds every label weight of the same representative. -/
theorem high_spin_direction (c : Constants) (j : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    let hV := trialPhysicalAnnulus_measurable c j 1
    ∃ C : ℕ → ℝ, (∀ p, 0 ≤ C p) ∧
      ∀ {u : ℝ} (hu : 0 < u), u ≤ M → u⁻¹ ≤ M →
      ∀ Y : NewtonSpin 1, ∃ D : Amp, Amplitude D ∧
        (∀ p, Amplitude (weightAmp (labelWeight p) D)) ∧
        (∀ p, normAmp (weightAmp (labelWeight p) D) ≤ C p * ‖Y‖) ∧
        (∀ q : Space3, D q ≠ 0 → u⁻¹ • q ∈ trialPhysicalAnnulus c j 1) ∧
        ∀ {g : Amp} (hg : Amplitude g),
          pairAmp D g = ⟪Y, newtonSpinProduct 1 (newton_indicator_amp hV (dilate_valid hu hg))⟫_ℂ := by
  intro hV
  let V := trialPhysicalAnnulus c j 1
  let a := (Real.exp (-(j : ℝ)^4) / 2) * c.mass / c.hbar
  let b := (2 * bandScale j ^ 16) * c.mass / c.hbar
  let lo := a / M
  let hi := M * b
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have ha : 0 < a := by dsimp only [a]; positivity [c.quantum]
  have hb : 0 ≤ b := by dsimp only [b]; positivity [c.quantum]
  have hlo : 0 < lo := div_pos ha hM₀
  have hhi : 0 ≤ hi := mul_nonneg hM₀.le hb
  refine ⟨spinDirectionWeight lo hi, fun p => by unfold spinDirectionWeight; positivity, ?_⟩
  intro u hu huUpper huInv Y
  obtain ⟨f, hf, hfNorm, hfPair⟩ := spinDirection_represent Y
  let D := dilate u⁻¹ (V.indicator f)
  have hfV := newton_indicator_amp hV hf
  have hD : Amplitude D := dilate_valid (inv_pos.mpr hu) hfV
  have hDNorm : normAmp D ≤ ‖Y‖ := by
    have hCut := annulus_indicator_contracts hV hf
    simpa only [D, normAmp, dilate_pair (inv_pos.mpr hu)] using hCut.trans hfNorm
  have hAnnularSupport (q : Space3) (hq : D q ≠ 0) : u⁻¹ • q ∈ V := by
    by_contra h
    apply hq
    funext i
    change (↑(u⁻¹ ^ (3 / 2 : ℝ)) : ℂ) * (V.indicator f) (u⁻¹ • q) i = 0
    rw [indicator_of_notMem h, Pi.zero_apply, mul_zero]
  have hSupport (q : Space3) (hq : D q ≠ 0) : lo ≤ ‖q‖ ∧ ‖q‖ ≤ hi := by
    have hqV := hAnnularSupport q hq
    have hAnnulus := trialPhysicalAnnulus_legEnergy c j (r := 1) zero_lt_one hqV
    have hLow : a ≤ ‖u⁻¹ • q‖ := by
      apply (div_le_iff₀ c.quantum).mpr
      rw [mul_comm ‖u⁻¹ • q‖ c.hbar]
      exact (le_div_iff₀ hMass).mp (by simpa only [div_one, legEnergy] using hAnnulus.1)
    have hHigh : ‖u⁻¹ • q‖ ≤ b := by
      apply (le_div_iff₀ c.quantum).mpr
      rw [mul_comm ‖u⁻¹ • q‖ c.hbar]
      exact (div_le_iff₀ hMass).mp (by simpa only [div_one, legEnergy] using hAnnulus.2)
    have huLower : M⁻¹ ≤ u := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hu) huInv
    have hNorm : ‖q‖ = u * ‖u⁻¹ • q‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hu).le, ← mul_assoc,
        mul_inv_cancel₀ hu.ne', one_mul]
    rw [hNorm]
    exact ⟨by simpa only [lo, div_eq_mul_inv, mul_comm a M⁻¹] using
        mul_le_mul huLower hLow ha.le hu.le,
      mul_le_mul huUpper hHigh (norm_nonneg _) hM₀.le⟩
  have hW (p : ℕ) := spinDirection_weighted hD hlo hhi hSupport p
  refine ⟨D, hD, fun p => (hW p).1, ?_, hAnnularSupport, ?_⟩
  · intro p
    exact (hW p).2.trans
      (mul_le_mul_of_nonneg_left hDNorm (by unfold spinDirectionWeight; positivity))
  · intro g hg
    calc
      _ = pairAmp (dilate u D) (dilate u g) := (dilate_pair hu D g).symm
      _ = pairAmp (V.indicator f) (dilate u g) := by rw [show dilate u D = _ from dilate_inverse hu _]
      _ = pairAmp f (V.indicator (dilate u g)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun q => by by_cases hq : q ∈ V <;> simp [hq]
      _ = _ := hfPair (newton_indicator_amp hV (dilate_valid hu hg))

end QG.Scalar.Fields
