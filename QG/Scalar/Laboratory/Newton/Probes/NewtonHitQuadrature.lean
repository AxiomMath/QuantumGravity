import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
import QG.Scalar.Fields.Newton.Spin.NewtonCommutingShear
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Energy.Traces.RegularEnergyProbeSymmetry

/-! Annular tests for the shift quadrature of the fitted energy centre. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open QG.Scalar.Geometry.Dirichlet (pair_sub_left)
open private exists_countable_annular_tests from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
open private annular_add annular_const_smul from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private regularEnergyAnnular_mate from QG.Scalar.Fields.Energy.Traces.RegularEnergyProbeSymmetry
open private shift_weighted_eq_zero from QG.Scalar.Fields.Newton.Spin.NewtonCommutingShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private def hitQuadratureAdjoint (u : Amp) : Amp :=
  Complex.I • undoScalar u + Complex.I • undoScalar (realMate u)

private theorem hit_quadrature_undo_annular {u : Amp} (hu : Annular u) :
    Annular (undoScalar u) := by
  obtain ⟨hValid, hSmooth, a, b, ha, hab, hSupport⟩ := hu
  refine ⟨undo_valid hValid, fun i m => ?_, a, b, ha, hab, fun k hk => ?_⟩
  · by_cases hi : i = sc
    · simpa only [undoScalar, hi, ite_true] using
        (contDiff_const (c := -Complex.I)).mul (hSmooth sc m)
    · simpa only [undoScalar, hi, ite_false] using hSmooth i m
  · funext i
    simp [undoScalar, hSupport k hk]

private theorem hit_quadrature_annular {u : Amp} (hu : Annular u) :
    Annular (hitQuadratureAdjoint u) :=
  annular_add (annular_const_smul _ (hit_quadrature_undo_annular hu))
    (annular_const_smul _ (hit_quadrature_undo_annular (regularEnergyAnnular_mate hu)))

private theorem hit_quadrature_pair {z u : Amp} (hz : Amplitude z) (hu : Amplitude u) :
    (pairAmp z (hitQuadratureAdjoint u)).re = (pairAmp (shiftAmp z) u).re := by
  have hMate : pairAmp (realMate (rotateScalar z)) u =
      conj (pairAmp (rotateScalar z) (realMate u)) := by
    rw [← mate_pair, mate_involutive]
  have hUndo (v : Amp) : pairAmp z (undoScalar v) = pairAmp (rotateScalar z) v := by
    rw [← undo_pair (rotateScalar z) v, undo_rotate]
  rw [hitQuadratureAdjoint, pair_add_right (amplitude_smul _ (undo_valid hu))
    (amplitude_smul _ (undo_valid (mate_valid hu))) hz,
    pair_smul_right, pair_smul_right, hUndo, hUndo, shiftAmp, pair_smul_left,
    pair_sub_left (rotate_valid hz) (mate_valid (rotate_valid hz)) hu, hMate]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, map_neg,
    Complex.conj_I, neg_neg, zero_mul, one_mul, Complex.sub_im, Complex.conj_im]
  ring

private theorem hit_quadrature_center_shift {c : Constants} (A : Shear c) {L : ℝ}
    (hL : 0 < L) {f : Amp} (hfE : Amplitude (toEnergy c f))
    (hF : Amplitude (toEnergy c (responseLargeKickCenterLabel A hL f))) :
    shift (toEnergy c (responseLargeKickCenterLabel A hL f)) = shift (toEnergy c f) := by
  let d := (dilationFrame hL).symm
    ((A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar))
  let r : Amp := (L⁻¹ : ℂ) • configuration d
  have hr : Amplitude r := amplitude_smul _ (config_valid d)
  have hrShift : shift r = 0 := by
    change shift ((L⁻¹ : ℂ) • configuration d) = 0
    rw [← Complex.ofReal_inv, shift_smul _ (config_valid d), shift_config, smul_zero]
  have hSplit : toEnergy c (responseLargeKickCenterLabel A hL f) =
      toEnergy c f + toEnergy c r := by
    change toEnergy c (f + r) = _
    funext k
    exact smul_add _ _ _
  have hrE : Amplitude (toEnergy c r) := by
    have h := amplitude_sub hF hfE
    rw [hSplit, add_sub_cancel_left] at h
    exact h
  have hrEShift : shift (toEnergy c r) = 0 :=
    shift_weighted_eq_zero hr hrE (fun k => by rw [norm_neg]) hrShift
  rw [hSplit, shift_add hfE hrE, hrEShift, add_zero]

/-- For every nonzero energy shift a countable family supplies an annular
test with a positive uniform margin on a neighbourhood of the input.
The exact comoving correction preserves the tested real pairing. -/
theorem newton_hit_quadrature {c : Constants} (A : Shear c) :
    ∃ G : Set Amp, G.Countable ∧ (∀ g ∈ G, Annular g) ∧
      ∀ y : Amp, Amplitude y → shift y ≠ 0 →
        ∃ g ∈ G, (pairAmp y g).re ≠ 0 ∧
        ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp},
          Amplitude f → Amplitude (toEnergy c f) →
          Amplitude (toEnergy c (responseLargeKickCenterLabel A hL f)) →
          normAmp (toEnergy c f - y) ≤ η →
          δ ≤ |(pairAmp (toEnergy c (responseLargeKickCenterLabel A hL f)) g).re| := by
  obtain ⟨U, hCount, hU, hTests⟩ := exists_countable_annular_tests
  refine ⟨hitQuadratureAdjoint '' U, hCount.image _, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hit_quadrature_annular (hU u hu)
  · intro y hy hShift
    have hyA := (shift_real hy).1
    have hyPos : 0 < normAmp (shiftAmp y) := by
      rw [← ampLp_norm hyA, norm_pos_iff]
      intro hzero
      have hRep : shiftAmp y =ᵐ[volume] 0 := by
        refine (frameRep_ampLp hyA).symm.trans ?_
        rw [hzero]
        exact realFrame_rep_zero
      apply hShift
      apply Subtype.ext
      apply frameRep_ext
      exact (shift_rep hy).trans (hRep.trans realFrame_rep_zero.symm)
    obtain ⟨u, hu, hPair⟩ := hTests (shiftAmp y) hyA hyPos
    let g := hitQuadratureAdjoint u
    have huA := (hU u hu).1
    have hg := (hit_quadrature_annular (hU u hu)).1
    have hNonzero : (pairAmp y g).re ≠ 0 := by
      rw [hit_quadrature_pair hy huA]
      exact hPair
    let a := |(pairAmp y g).re|
    have ha : 0 < a := abs_pos.mpr hNonzero
    have hgPos : 0 < normAmp g := by
      by_contra! hn
      have hBound := (Complex.abs_re_le_norm _).trans (pair_bound hy hg)
      exact not_lt_of_ge (hBound.trans (mul_nonpos_of_nonneg_of_nonpos
        (Real.sqrt_nonneg _) hn)) ha
    let η := a / (2 * normAmp g)
    refine ⟨g, ⟨u, hu, rfl⟩, hNonzero, a/2, half_pos ha, η,
      div_pos ha (mul_pos two_pos hgPos), ?_⟩
    intro L hL f _ hf hF hClose
    have hError : |(pairAmp (toEnergy c f) g).re - (pairAmp y g).re| ≤ a/2 := by
      rw [← Complex.sub_re, ← pair_sub_left hf hy hg]
      calc
        _ ≤ ‖pairAmp (toEnergy c f - y) g‖ := Complex.abs_re_le_norm _
        _ ≤ normAmp (toEnergy c f - y) * normAmp g := pair_bound (amplitude_sub hf hy) hg
        _ ≤ η * normAmp g := mul_le_mul_of_nonneg_right hClose hgPos.le
        _ = a/2 := by dsimp [η]; field_simp [hgPos.ne']
    have hTriangle := abs_add_le ((pairAmp (toEnergy c f) g).re)
      (-((pairAmp (toEnergy c f) g).re - (pairAmp y g).re))
    rw [neg_sub, add_sub_cancel, abs_sub_comm (pairAmp y g).re] at hTriangle
    change a ≤ _ at hTriangle
    have hMargin : a/2 ≤ |(pairAmp (toEnergy c f) g).re| := by
      linarith only [hTriangle, hError]
    have hAE : shiftAmp (toEnergy c (responseLargeKickCenterLabel A hL f)) =ᵐ[volume]
        shiftAmp (toEnergy c f) := by
      refine (shift_rep hF).symm.trans ?_
      rw [hit_quadrature_center_shift A hL hf hF]
      exact shift_rep hf
    rw [hit_quadrature_pair hF huA, realFrame_pair_congr hAE EventuallyEq.rfl,
      ← hit_quadrature_pair hf huA]
    exact hMargin

end QG.Scalar.Laboratory
