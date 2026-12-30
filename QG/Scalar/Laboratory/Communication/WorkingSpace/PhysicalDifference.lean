import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalSpectrum
import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalWeights
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifference

/-! The difference of two physical Weyls is controlled on their common
first-order joint graph by one insertion and the scalar CCR phase. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Spectral Fields
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

private theorem stone_one_sub_norm {H : Hilbert} {X : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone X U) {v y : H.E} (hy : Graph X.operator v y) :
    ‖U 1 v - v‖ ≤ ‖y‖ := by
  have hZero : U 0 v = v := calc
    U 0 v = X.bounded (wave 0) v := hU.1 0 v
    _ = v := by rw [waveZero, boundedOne]
  simpa only [hZero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => U t v)
      (f' := fun t => Complex.I • U t y) (fun t _ => (stoneAlong hU hy t).2.hasDerivWithinAt)
      (fun t _ => by simp only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, le_refl])

/-- At every scale the physical Weyl difference uses only the original
third weighted norm of the difference label and the bare norm of the
second label. The physical joint graph is the carried ordinary joint PVM. -/
theorem physical_weyl_rowDifference {c : Constants} (x : Realized c)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (w : Field x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {f g : Amp},
      Amplitude f → Amplitude g → WeightedLabel f → WeightedLabel g →
      RowDifference (physicalSpectrum x S) (LinearIsometryEquiv.refl ℂ x.H.E) 1
        ((C * (1 + Real.log L)^7 + normAmp g) *
          normAmp (weightAmp (labelWeight 3) (f - g)))
        (unitaryOp (w.W (dilate L f))) (unitaryOp (w.W (dilate L g))) := by
  obtain ⟨C, hC, hPrice⟩ := physical_field_price A S B 0
  refine ⟨C, hC, ?_⟩
  intro L hL f g hf hg hfW hgW v b hv
  let u := x.J.symm v
  let d := f - g
  let F := dilate L f
  let G := dilate L g
  let D := dilate L d
  let N := normAmp (weightAmp (labelWeight 3) d)
  let γ := ordinaryPhase G D
  have hLpos := zero_lt_one.trans_le hL
  have hF : Amplitude F := dilate_valid hLpos hf
  have hG : Amplitude G := dilate_valid hLpos hg
  have hd : Amplitude d := amplitude_sub hf hg
  have hD : Amplitude D := dilate_valid hLpos hd
  have hdW : WeightedLabel d := by
    simpa only [d, sub_eq_add_neg, neg_one_smul] using hfW.add (hgW.smul (-1 : ℂ))
  have hU : (S.jointEnergy c.hbar 1).graphBound 1 u b :=
    (physicalSpectrum_graphBound_iff x S 1 v b).mp (by simpa only [Nat.cast_one] using hv)
  have hU0 := PlanePrice.bound_lower (S.joint_nonnegative c.quantum zero_le_one)
    (by decide : (0 : ℕ) ≤ 1) (by simpa only [Nat.cast_one] using hU)
  obtain ⟨p, hp, hpN⟩ := hU0
  have hNorm : ‖u‖ ≤ b := by
    rw [Nat.cast_zero, powerZero] at hp
    rw [hp]
    exact hpN
  let X := (generators A S B D).1
  have hStone : Stone X (fun t => A.W S B (t • D)) := (generators_spec A S B hD).1
  have hU1 : (S.jointEnergy c.hbar 1).graphBound (0+1 : ℕ) u b := by
    simpa only [zero_add, Nat.cast_one] using hU
  obtain ⟨y, hy, z, hz, hZ⟩ := hPrice hL hd hdW hStone hU1
  rw [Nat.cast_zero, powerZero] at hz
  have hInc : ‖A.W S B D u - u‖ ≤ C * (1 + Real.log L)^7 * N * b := by
    have hY : ‖y‖ ≤ C * (1 + Real.log L)^7 * N * b := by
      simpa only [hz, zero_add, mul_one] using hZ
    exact (by simpa only [one_smul] using stone_one_sub_norm hStone hy :
      ‖A.W S B D u - u‖ ≤ ‖y‖).trans hY
  have hPhase : γ = wave (-1) (pairAmp g d).im := by
    simp only [γ, G, D, ordinaryPhase, dilate_pair hLpos, wave, Complex.ofReal_neg, mul_neg, neg_mul, one_mul]
  have hγ : ‖γ‖ = 1 := by rw [hPhase, waveNorm]
  have hPhaseBound : ‖1 - γ‖ ≤ normAmp g * N := by
    rw [norm_sub_rev, hPhase]
    have h := wave_sub_bound (-1) (pairAmp g d).im 0
    simp only [wave, mul_zero, Complex.ofReal_zero, Complex.exp_zero, sub_zero,
      abs_neg, abs_one, one_mul] at h
    refine h.trans ((Complex.abs_im_le_norm _).trans ((pair_bound hg hd).trans ?_))
    exact mul_le_mul_of_nonneg_left (weightedLabel_norm hd hdW 3) (Real.sqrt_nonneg _)
  have hSum : G + D = F := by
    rw [show G + D = dilate L (g + d) from (dilate_add_amp L g d).symm]
    simp only [d, F, add_sub_cancel]
  have hCCR : A.W S B G (A.W S B D u) = γ • A.W S B F u := by
    rw [A.W_mul S B hG hD, hSum]
  have hBreak : γ • (A.W S B F u - A.W S B G u) =
      A.W S B G (A.W S B D u - u) + (1 - γ) • A.W S B G u := by
    rw [map_sub, hCCR, smul_sub, sub_smul, one_smul]
    abel
  have hFAct : w.W F v = x.J (A.W S B F u) := by
    simpa only [u, x.J.apply_symm_apply] using field_action x A S B hx w hF (x.J.symm v)
  have hGAct : w.W G v = x.J (A.W S B G u) := by
    simpa only [u, x.J.apply_symm_apply] using field_action x A S B hx w hG (x.J.symm v)
  change ‖w.W F v - w.W G v‖ ≤ (C * (1 + Real.log L)^7 + normAmp g) * N * b
  rw [hFAct, hGAct, ← map_sub, x.J.norm_map]
  calc
    _ = ‖γ • (A.W S B F u - A.W S B G u)‖ := by rw [norm_smul, hγ, one_mul]
    _ ≤ ‖A.W S B D u - u‖ + ‖1 - γ‖ * ‖u‖ := by
      rw [hBreak]
      exact (norm_add_le _ _).trans_eq (by simp only [norm_smul, LinearIsometryEquiv.norm_map])
    _ ≤ C * (1 + Real.log L)^7 * N * b + (normAmp g * N) * b := by
      exact add_le_add hInc (mul_le_mul hPhaseBound hNorm (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
