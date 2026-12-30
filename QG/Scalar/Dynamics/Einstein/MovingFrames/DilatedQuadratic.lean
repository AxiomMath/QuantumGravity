import QG.Scalar.Dynamics.Einstein.Fluctuations.DilatedPlane
import QG.Scalar.Fields.Returns.Closing.RareReturnWickControl
import QG.Boson.Removal.Extension

/-! Graph control of the comoving shear quadratic at a general fitted centre. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Removal Fields
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private shiftAmp_dilate' from QG.Scalar.Fields.Returns.Sharp.SharpReturnSecondShift
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false

private theorem undilated_shift_joint_weight {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    (m : ℕ) (hw : Amplitude (weightAmp (jointLabelWeight m) f)) :
    let u := dilate L⁻¹ (frameRep (shift (dilate L f)))
    Amplitude (weightAmp (jointLabelWeight m) u) ∧
      normAmp (weightAmp (jointLabelWeight m) u) ≤ 2 * normAmp (weightAmp (jointLabelWeight m) f) := by
  dsimp only
  have he := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
  rw [shiftAmp_dilate', show dilate L⁻¹ (dilate L (shiftAmp f)) = shiftAmp f by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (shiftAmp f)] at he
  have hW : weightAmp (jointLabelWeight m) (dilate L⁻¹ (frameRep (shift (dilate L f))))
      =ᵐ[volume] weightAmp (jointLabelWeight m) (frameRep (shift f)) :=
    (he.trans (shift_rep hf).symm).mono fun k hk => by simp only [weightAmp, hk]
  obtain ⟨hValid, hNorm⟩ := weighted_shift_bound (jointLabelWeight m)
    (fun k => by simp only [jointLabelWeight, norm_neg]) hf hw
  exact ⟨amplitude_congr hW.symm hValid, (norm_congr hW).trans_le hNorm⟩

set_option maxHeartbeats 1200000 in
/-- The comoving quadratic on the joint energy and occupation graph costs `L^ε/L`
times the contracted amplitude moment. -/
theorem joint_dilated_quadratic_control {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ {L : ℝ} (hL : 1 ≤ L) {f : Amp}, Amplitude f →
      (∀ m : ℕ, Amplitude (weightAmp (jointLabelWeight m) f)) →
      ((A.form (shift (dilate L f))).quadraticPart.pullback
        (dilationFrame (zero_lt_one.trans_le hL))).GraphControl S B (S.jointEnergy c.hbar 1)
        (fun m => C m * (L ^ ε / L) * normAmp (weightAmp (jointLabelWeight (2 * (m + 1) + 2)) f)) := by
  obtain ⟨J, K, hJ, hMeas, _, hKernel, _, hZero, hEval⟩ := rareReturn_supported_shear A
  choose C hC hReal using fun m => realizes_joint_plane S c.quantum m
  choose D hD hPlane using fun m : ℕ => joint_dilated_plane A.cut hJ hε (m + 1)
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => 3 * n * C m * D m * 2, fun m => by positivity [hC m, hD m], ?_⟩
  intro L hL f hf hfWeight m
  have hL₀ := zero_lt_one.trans_le hL
  let d := shift (dilate L f)
  let g := dilate L⁻¹ (frameRep d)
  let U := dilationFrame hL₀
  let P := (A.form d).quadraticPart.pullback U
  let F (i : Spins 3) := firstLeg (i 0) (rareReturn_dilatedShell L (fun k => K k i)) g
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ :=
    ((∫ p, F i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re : ℂ)
  have hSum (u v : realFrameSpace) : (∑ i, W i u v) = (A.A d (U u) (U v) : ℂ) := by
    rw [hEval, Complex.re_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rareReturn_dilated_pair_symbol hL₀ (fun k => K k i) (i 0) (i 1) (i 2) (frameRep d) u v]
  let V := jointLabelWeight (2 * (m + 1) + 2)
  let M := D m * (L ^ ε / L) * (2 * normAmp (weightAmp V f))
  have hCoefficient : 0 ≤ D m * (L ^ ε / L) := by positivity [hD m]
  have hM : 0 ≤ M :=
    mul_nonneg hCoefficient (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  obtain ⟨hgWeight, hgNorm⟩ := undilated_shift_joint_weight hL₀ hf _ (hfWeight (2 * (m + 1) + 2))
  let G := graphInverse (S.jointEnergy c.hbar 1)
  have hW (i : Spins 3) : Realizes S G m
      (fun u v => W i u u + -2 * W i u v + W i v v) (C m * M) := by
    obtain ⟨hF, hCost, hNorm⟩ := hPlane m (hMeas i) (fun k => hKernel k i)
      (fun k => hZero k i) hL (i 0) hg hgWeight
    refine hReal m (i 1) (i 2) (F i) M hM hF hCost (hNorm.trans ?_)
    exact pow_le_pow_left₀ (mul_nonneg hCoefficient (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hgNorm hCoefficient) _
  have h := (realizes_sum (fun i : Spins 3 => hW i)).smul (-3)
  simp only [norm_neg, Complex.norm_ofNat, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  have hPrice : 3 * ((Fintype.card (Spins 3) : ℝ) * (C m * M)) =
      (3 * n * C m * D m * 2) * (L ^ ε / L) * normAmp (weightAmp V f) := by
    unfold n M
    ring
  rw [hPrice] at h
  have hE := S.jointScale c.quantum zero_le_one
  refine extend_realization (X := P.stoneSpectrum S B) c.quantum hE.nonnegative
    (hE.core zero_le_one) h ?_
  intro v
  obtain ⟨y, hy, hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  have hB (z z' : realFrameSpace) : P.B z z' = 3 * A.A d (U z) (U z') := A.form_B _ _ _
  rw [hCoeff]
  simp only [show P.r = 0 from rfl, show P.L = 0 from rfl, zero_apply, Complex.ofReal_zero,
    mul_zero, sub_zero, zero_sub, hB, Finset.sum_add_distrib, ← Finset.mul_sum, hSum,
    map_sub, sub_apply]
  rw [A.swap₂ d (U v) (U u)]
  push_cast
  ring

end QG.Scalar.Dynamics.Einstein
