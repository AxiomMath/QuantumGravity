import QG.Scalar.Laboratory.Controls.PacketEnvelopes

/-! Multiplication by a position character is an admissible envelope
change and translates the exact physical packet amplitude. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open ScalarModel.Lab (Envelopes Forty centres envelopeTransform packet)
open Canonical.InstalledSupply (packetAmp positionLeg)
open private cis_add_l from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false

private theorem envelopeTransform_character (f : Space3 → ℂ) (u a k : Space3) (ξ : ℝ) :
    envelopeTransform (fun r => cis ⟪u, ξ • r + a⟫_ℝ * f r) k =
      cis ⟪u, a⟫_ℝ * envelopeTransform f (k - ξ • u) := by
  unfold envelopeTransform
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  have hArg : -⟪k, r⟫_ℝ + ⟪u, ξ • r + a⟫_ℝ = ⟪u, a⟫_ℝ + -⟪k - ξ • u, r⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left]
    ring
  change cis (-⟪k, r⟫_ℝ) * (cis ⟪u, ξ • r + a⟫_ℝ * f r) =
    cis ⟪u, a⟫_ℝ * (cis (-⟪k - ξ • u, r⟫_ℝ) * f r)
  calc
    _ = cis (-⟪k, r⟫_ℝ + ⟪u, ξ • r + a⟫_ℝ) * f r := by rw [cis_add_l, mul_assoc]
    _ = _ := by rw [hArg, cis_add_l, mul_assoc]

private theorem envelopeTransform_plane (f : Space3 → ℂ) (u k : Space3) :
    envelopeTransform (fun r => cis ⟪u, r⟫_ℝ * f r) k = envelopeTransform f (k - u) := by
  simpa only [one_smul, add_zero, inner_zero_right, cis, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul] using envelopeTransform_character f u 0 k 1

/-- Every envelope is modulated at its actual position. Its scale and
all modulus-based requirements are preserved. -/
def modulatedEnvelopes (E : Envelopes) (p : Forty) : Envelopes where
  ξ := E.ξ
  scale := E.scale
  F i r := cis ⟪p i, E.ξ • r + centres i⟫_ℝ * E.F i r
  smooth i := by
    let F (r : Space3) := cis ⟪p i, E.ξ • r + centres i⟫_ℝ * E.F i r
    have hF (n : ℕ) : ContDiff ℝ n F := by
      have hArg : ContDiff ℝ n (fun r : Space3 => ⟪p i, E.ξ • r + centres i⟫_ℝ) :=
        contDiff_const.inner ℝ (by fun_prop)
      exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hArg)).cexp).mul ((E.smooth i).1 n)
    have hNorm (r : Space3) : ‖F r‖ = ‖E.F i r‖ := by
      simp only [F, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
    change (∀ n : ℕ, ContDiff ℝ n F) ∧ Integrable F ∧ (∫ r, ‖F r‖ ^ 2) = 1 ∧
      HasCompactSupport (envelopeTransform F) ∧
      ∀ m : ℕ, Integrable (fun r => (1 + ‖r‖)^m * ‖F r‖^2)
    refine ⟨hF, (E.smooth i).2.1.norm.mono' (hF 0).continuous.aestronglyMeasurable
      (ae_of_all _ fun r => (hNorm r).le), ?_, ?_, ?_⟩
    · simpa only [hNorm] using (E.smooth i).2.2.1
    · have hShift := (E.smooth i).2.2.2.1.comp_homeomorph (Homeomorph.addRight (-(E.ξ • p i)))
      have hCompact : HasCompactSupport
          (fun k => envelopeTransform (E.F i) (k - E.ξ • p i)) := by
        simpa [Function.comp_def, sub_eq_add_neg] using hShift
      rw [show envelopeTransform F = (fun k =>
        cis ⟪p i, centres i⟫_ℝ * envelopeTransform (E.F i) (k - E.ξ • p i)) from
        funext (fun k => envelopeTransform_character (E.F i) (p i) (centres i) k E.ξ)]
      exact hCompact.mul_left
    · intro m
      simpa only [hNorm] using (E.smooth i).2.2.2.2 m

theorem positionLeg_modulated (E : Envelopes) (p : Forty) (j : ℕ) (i : Fin 40) (X : Space3) :
    positionLeg (modulatedEnvelopes E p) j i X = cis ⟪p i, X⟫_ℝ * positionLeg E j i X := by
  have hX : E.ξ • (E.ξ⁻¹ • (X - centres i)) + centres i = X := by
    rw [smul_smul, mul_inv_cancel₀ E.scale.ne', one_smul, sub_add_cancel]
  simp only [positionLeg, modulatedEnvelopes, hX]
  ac_rfl

private theorem cis_sum_forty (a : Fin 40 → ℝ) :
    cis (∑ i, a i) = ∏ i, cis (a i) := by
  classical
  have h (I : Finset (Fin 40)) : cis (∑ i ∈ I, a i) = ∏ i ∈ I, cis (a i) := by
    induction I using Finset.induction_on with
    | empty => simp [cis]
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, cis_add_l, ih]
  exact h Finset.univ

/-- The product of the forty modulated legs is the original packet
times the position character at the physical configuration. -/
theorem packet_modulated (E : Envelopes) (p : Forty) (j : ℕ) (X : Forty) :
    packet (modulatedEnvelopes E p) j X =
      cis (∑ i, ⟪p i, X i⟫_ℝ) * packet E j X := by
  change (∏ i, positionLeg (modulatedEnvelopes E p) j i (X i)) =
    cis (∑ i, ⟪p i, X i⟫_ℝ) * ∏ i, positionLeg E j i (X i)
  simp_rw [positionLeg_modulated, cis_sum_forty, Finset.prod_mul_distrib]

/-- Modulation translates physical momentum by the dual position
frequency divided by the physical scale and length conversion. -/
theorem packetAmp_modulated (c : Constants) (E : Envelopes) (p : Forty) (j : ℕ) (i : Fin 40) :
    packetAmp c (modulatedEnvelopes E p) j i =
      fun k => packetAmp c E j i (k - (physicalS j * c.length)⁻¹ • p i) := by
  funext k a
  have hScale : 0 < physicalS j * c.length :=
    mul_pos (by unfold physicalS; positivity) (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hArg : (physicalS j * c.length) • (k - (physicalS j * c.length)⁻¹ • p i) =
      (physicalS j * c.length) • k - p i := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hScale.ne', one_smul]
  have hLeg : positionLeg (modulatedEnvelopes E p) j i =
      fun X => cis ⟪p i, X⟫_ℝ * positionLeg E j i X :=
    funext (positionLeg_modulated E p j i)
  rw [packetAmp, packetAmp, hArg, hLeg, envelopeTransform_plane]

end QG.Scalar.Measurements.Laboratory
