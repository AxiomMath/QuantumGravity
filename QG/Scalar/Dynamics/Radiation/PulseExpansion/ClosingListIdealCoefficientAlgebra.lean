import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCoefficientPrimitive

/-! Exact sign of the second translated shear and extension of a colour
velocity to the common contact prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private idealImpulseDrift_linear
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulseDriftAlgebra
open private riesz riesz_smul from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private pulseVelocity_insert from QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionVelocity
open private idealColourAmp_ae_zero
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {H : Hilbert} {N : ℕ}

private theorem idealImpulseDrift_opposite (A : Shear c) {e : Amp} (he : Amplitude e) :
    idealImpulseDrift A (-e) e =ᵐ[volume] -idealImpulseDrift A e 0 := by
  unfold idealImpulseDrift
  rw [shift_neg he, shift_zero]
  let d := shift e
  have hL : ((A.form (-d)).translated d).L = -((A.form d).translated 0).L := by
    rw [idealImpulseDrift_linear, idealImpulseDrift_linear]
    ext v
    simp only [map_neg, map_zero, smul_apply, smul_eq_mul, neg_apply, add_apply, zero_apply, mul_zero]
    ring
  change configuration (((A.form (-d)).translated d).drift (-1/c.hbar)) =ᵐ[volume]
    -configuration (((A.form d).translated 0).drift (-1/c.hbar))
  unfold WickForm.drift
  rw [hL]
  let F : realFrameSpace →L[ℝ] ℝ := ((A.form d).translated 0).L
  have hR : riesz (-F) = -riesz F := by
    calc
      riesz (-F) = riesz ((-1 : ℝ) • F) :=
        congrArg (riesz (E := realFrameSpace)) (neg_one_smul ℝ F).symm
      _ = (-1 : ℝ) • riesz F := riesz_smul (E := realFrameSpace) F (-1)
      _ = -riesz F := neg_one_smul ℝ (riesz F)
  let τ : ℝ := -1/c.hbar
  change configuration ((-τ) • riesz (-F)) =ᵐ[volume]
    -configuration ((-τ) • riesz F)
  rw [hR,smul_neg]
  let u : realFrameSpace := (-τ) • riesz F
  change configuration (-u) =ᵐ[volume] -configuration u
  have h := config_smul (-1 : ℝ) u
  rw [neg_one_smul ℝ u] at h
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using h

private theorem idealPulse_zero_velocity (S : Sectors H) (c : Constants) (R : Op H) :
    idealColourVelocity S c R zero_amplitude =ᵐ[volume] 0 := by
  apply idealColourAmp_ae_zero (idealColourVelocity_amplitude S c R zero_amplitude)
  exact le_antisymm (by simpa only [normAmp_zero, pow_two, mul_zero] using
    idealColourVelocity_norm S c R zero_amplitude) (Real.sqrt_nonneg _)

private def idealPulsePrefixColour (d M : ℕ) (i : Fin 2) : Finset ℕ :=
  (Finset.range M).filter fun n => Nat.sqrt (d+n) % 2 = i.val

private theorem idealPulsePrefixColour_velocity
    {P : WickVertexCubeFamily N} {R : WickShellRamp} {ρ : ℝ → ℝ}
    {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : PulseContacts P R ρ w S B) {L : ℝ} (hL : 1 ≤ L) {q : ℕ}
    (hSize : 6*pulseWidth L^q ≤ L) {M : ℕ} (hM : ⌊pulseWidth L⌋₊ ≤ M)
    {X : Amp} (hX : Amplitude X) (hs : ∀ k ∉ pulseRegion L q, X k = 0) (i : Fin 2) :
    idealColourVelocity S c (pulseContactBlock S B (pulseIndices w L q i)) hX =ᵐ[volume]
      idealColourVelocity S c (pulseContactBlock S B (idealPulsePrefixColour w.d M i)) hX := by
  have hSubset : pulseIndices w L q i ⊆ idealPulsePrefixColour w.d M i := by
    intro n hn
    obtain ⟨hn,hParity,_⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le hM),hParity⟩
  have hUnused (n : ℕ) (hn : n ∈ idealPulsePrefixColour w.d M i) (hnot : n ∉ pulseIndices w L q i) :
      ¬ (idealColourLocalRegion w n ∩ pulseRegion L q).Nonempty := by
    intro he
    have hn' := (pulseRegion_shell w hL hSize he).1
    apply hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_iff_add_one_le.mpr (Nat.le_floor (by simpa using hn'))),
        (Finset.mem_filter.mp hn).2,he⟩
  exact (pulseContactBlock_stable hρ₀ hρ₁ hB hSubset hUnused hX hs).2.1

private theorem idealPulsePrefix_velocity_join (S : Sectors H) (B : ℕ → Op H)
    (c : Constants) (d M : ℕ) {X : Amp} (hX : Amplitude X) :
    idealColourVelocity S c (pulseContactBlock S B (Finset.range M)) hX =ᵐ[volume]
      idealColourVelocity S c (pulseContactBlock S B (idealPulsePrefixColour d M 0)) hX +
      idealColourVelocity S c (pulseContactBlock S B (idealPulsePrefixColour d M 1)) hX := by
  let p : ℕ → Prop := fun n => Nat.sqrt (d+n) % 2 = 0
  let F n := wickVertexDyadic_physicalSymmetry S (B n)
  have hFilter : idealPulsePrefixColour d M 1 = (Finset.range M).filter (fun n => ¬ p n) := by
    ext n
    simp only [idealPulsePrefixColour, Finset.mem_filter, p]
    change (_ ∧ Nat.sqrt (d+n) % 2 = 1) ↔ (_ ∧ ¬ Nat.sqrt (d+n) % 2 = 0)
    have h := Nat.mod_lt (Nat.sqrt (d+n)) (by decide : 0 < 2)
    constructor <;> rintro ⟨hn,hParity⟩ <;> exact ⟨hn, by omega⟩
  have hSum : pulseContactBlock S B (Finset.range M) =
      pulseContactBlock S B (idealPulsePrefixColour d M 0) +
      pulseContactBlock S B (idealPulsePrefixColour d M 1) := by
    rw [hFilter]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range M) p F).symm
  rw [hSum]
  exact pulseVelocity_insert S c _ _ hX

private theorem idealPulseEnergy_congr (c : Constants) {L : ℝ} (hL : 0 < L)
    {u v : Amp} (h : u =ᵐ[volume] v) : pulseEnergy c L u =ᵐ[volume] pulseEnergy c L v := by
  filter_upwards [dilate_congr_amp (inv_pos.mpr hL) h] with k hk
  simp only [pulseEnergy, toEnergy, weightedAmp, Pi.smul_apply, hk]

end QG.Scalar.Dynamics.Radiation
