import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! The protected-centre threshold gives a uniform normalized opening-square margin. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private annular_const_smul amp_zero_of_annular_tests from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

private theorem newton_center_eq_of_annular_means {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (h : ∀ b, Annular b → (pairAmp f b).im = (pairAmp g b).im) :
    f =ᵐ[volume] g := by
  have hDiff : f - g =ᵐ[volume] (0 : Amp) := by
    apply amp_zero_of_annular_tests (amplitude_sub hf hg)
    intro b hb
    have hRe : (pairAmp f b).re = (pairAmp g b).re := by
      simpa only [pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] using h (Complex.I • b) (annular_const_smul _ hb)
    rw [sub_eq_add_neg, pair_add_right hf (amplitude_neg hg) hb.1, ← neg_one_smul ℂ g,
      pair_smul_right, neg_one_mul, ← sub_eq_add_neg, Complex.sub_re, ← pair_conj f b,
      ← pair_conj g b, Complex.conj_re, Complex.conj_re, hRe, sub_self]
  exact hDiff.mono fun k hk => sub_eq_zero.mp hk

/-- One scale threshold gives the comoving square margin for every opening
in the good family of zero-wait singleton histories. -/
theorem newton_center_margin {c : Constants} {x : Realized c} {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) {J : ℝ}
    (hProtect : Canonical.BH.protectedCentres w e J) (D : Set Label)
    (hGood : Canonical.GoodFamily e ((fun z : Label => [(z, (0 : ℝ))]) '' D)) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) z, z ∈ D →
      responseCoherentSquareCenter
          (responseLargeKickCenterLabel A hL (amplitude c.hbar z)) +
        (c.length ^ 2)⁻¹ ≤ (J / 2) / c.length ^ 2 := by
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hJVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hAssigned
  have hLength : 0 < c.length ^ 2 :=
    pow_pos (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)) 2
  obtain ⟨bound, _, hJ, hFamily⟩ := hProtect.bound
  filter_upwards [hFamily _ hGood] with L hProtected
  intro hL z hz
  have hd : [(z, (0 : ℝ))] ∈ (fun y : Label => [(y, (0 : ℝ))]) '' D := ⟨z, hz, rfl⟩
  have hMark : Mark [(z, (0 : ℝ))] [(z, (0 : ℝ))] := by
    right
    refine ⟨0, by simp, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp [prefixAt]
  let u := L • dilate L (toAmp c (Canonical.follow e [(z, (0 : ℝ))]))
  let u₀ := L • dilate L (amplitude c.hbar z)
  have hu : Amplitude u :=
    line_valid (dilate_valid hL (mark_toAmp e hGood hd hMark)) L
  have hu₀ : Amplitude u₀ := line_valid (dilate_valid hL (amplitude_valid c.quantum z)) L
  have hLaunch : u =ᵐ[volume] u₀ := by
    have hReg := regular_of_goodFamily e hGood hd
    obtain ⟨hSmooth, δ, hδ, hSize, _⟩ := regular_restart e hReg (i := 0) (by simp)
    have hStart : Canonical.restart e [(z, (0 : ℝ))] 0 = energyData c z := by
      simp [Canonical.restart, Canonical.follow]
    have hFollow : Canonical.follow e [(z, (0 : ℝ))] =ᵐ[volume] energyData c z := by
      have hInit := (e.evolution _ δ hSmooth hSize hδ).1.1
      rw [hStart] at hInit
      simpa [Canonical.follow] using hInit
    have hAmp : toAmp c (Canonical.follow e [(z, (0 : ℝ))]) =ᵐ[volume]
        toAmp c (energyData c z) :=
      hFollow.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
    exact (dilate_congr_amp hL (hAmp.trans (energy_toAmp_ae c z))).mono
      fun _ hk => congrArg (fun v : Fibre => L • v) hk
  obtain ⟨g, hg, hMean, _, hBound⟩ := hProtected _ hd _ hMark
  have hCut : x.J.symm (w.W u x.o) = A.W S B u S.vac := by
    rw [← hJVac, field_action x A S B hx w hu, x.J.symm_apply_apply]
  have hCenter : g =ᵐ[volume] centre A u := by
    apply newton_center_eq_of_annular_means hg (centre_valid A hu)
    intro b hb
    have hActual := (hMean b hb).2
    change rawMean (w.freeΦ b) (x.J.symm (w.W u x.o)) = _ at hActual
    rw [hCut] at hActual
    have hOrdinary := (centre_mean A S B hu hb.1 (field_ordinary x A S B hx w hb.1)).2
    linarith [hActual.symm.trans hOrdinary]
  have hCentreLaunch : centre A u =ᵐ[volume] centre A u₀ := by
    have hCorrection : correction A u = correction A u₀ := by
      rw [correction, correction, shift_congr hu hu₀ hLaunch]
    simp only [centre, hCorrection]
    exact hLaunch.mono fun _ hk => by rw [Pi.add_apply, Pi.add_apply, hk]
  have hWeighted : weightedAmp g (ScalarModel.BH.frequency c) =ᵐ[volume]
      weightedAmp (centre A u₀) (ScalarModel.BH.frequency c) :=
    (hCenter.trans hCentreLaunch).mono fun k hk => by simp only [weightedAmp, hk]
  rw [normAmp_congr hWeighted, newton_center_frequency_identity A hL] at hBound
  apply (le_div_iff₀ hLength).2
  rw [add_mul, inv_mul_cancel₀ hLength.ne', mul_comm (responseCoherentSquareCenter _)]
  linarith

end QG.Scalar.Fields
