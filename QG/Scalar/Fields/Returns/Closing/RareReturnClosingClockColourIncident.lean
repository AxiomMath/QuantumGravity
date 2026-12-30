import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalSupport
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyRelative
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthOpening
import QG.Spectral.Powers

/-! The actual first-kick remainder lies in the soft spectator window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private strength_opening_norm from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthOpening

/-- Read the exact one-leg annular support of the first kick and its
subtracted first jet into the vacuum projection, at every signed
free date and after the original incident energy cap. -/
theorem rareReturn_closing_colour_incident_vacuum {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {δ M L h : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 0 < L)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (hSoft : 2*(1+M)*rareReturn_annularLog δ L/L ≤ h) (b s d : ℝ) :
    let E := (S.fock c.hbar).energy
    let N := relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi h}
      (measurableSet_Ioi.preimage continuous_norm.measurable)
    let P := (N.spectral S).P (Iio 1)
    let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
    let v := E.P (Iic d) ((S.fock c.hbar).free s r)
    P v = v ∧ E.P (Iic d) v = v := by
  intro E N P r v
  have hr : P r = r := by
    apply S.ext
    intro n
    filter_upwards [N.spectral_event S (Iio 1) measurableSet_Iio n r,
      (rareReturn_closing_incident_annulus A S B hδ hM hL hg hBand hOpening b).2 n]
      with k hk hv
    rw [hk]
    by_cases hh : ∃ j : Fin n, h < ‖k j‖
    · obtain ⟨j, hj⟩ := hh
      have hz : S.wave n r k = 0 := hv ⟨j, fun he => (he.2.trans hSoft).not_gt hj⟩
      simp only [hz, ite_self]
    · push Not at hh
      have hz : N.value n k = 0 := by
        change (∑ j : Fin n, if ‖k j‖ ∈ Ioi h then (1 : ℝ) else 0) = 0
        simp only [mem_Ioi, not_lt.mpr (hh _), ite_false, Finset.sum_const_zero]
      simp only [hz, mem_Iio, zero_lt_one, ite_true]
  have hComm {f : ℝ → ℂ} (hf : IsBoundedBorel f) (z : H.E) :
      P (E.bounded f z) = E.bounded f (P z) := by
    change (N.spectral S).P (Iio 1) (E.bounded f z) = E.bounded f ((N.spectral S).P (Iio 1) z)
    rw [← boundedInd _ measurableSet_Iio]
    exact wickVertexDyadic_energyShell_commute S c.hbar N (indBB measurableSet_Iio) hf z
  have hCap (z : H.E) : P (E.P (Iic d) z) = E.P (Iic d) (P z) := by
    rw [← boundedInd E measurableSet_Iic]
    exact hComm (indBB measurableSet_Iic) z
  constructor
  · change P (E.P (Iic d) (E.bounded (forward c.hbar s) r)) = _
    rw [hCap, hComm (forwardBB c.hbar s), hr]
    rfl
  · exact DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_rfl (a := d))).1
      ((S.fock c.hbar).free s r)

/-- The compensated incident norm is proportional to the modulus of
strength, uniformly over the full real Weyl line. -/
theorem rareReturn_closing_colour_incident_strength {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {g : Amp} (hg : Amplitude g)
    {opening : H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0) (b : ℝ) :
    ‖A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening‖ ≤ 2*‖opening‖*|b| := by
  let U (t : ℝ) := A.W S B ((t : ℂ) • g)
  let f (t : ℝ) := U t S.vac
  have hGroup (s t : ℝ) (v : H.E) : U s (U t v) = U (s+t) v := by
    dsimp only [U]
    rw [A.W_mul S B (amplitude_smul _ hg) (amplitude_smul _ hg), ← add_smul, ← Complex.ofReal_add]
    have hPhase : ordinaryPhase ((s : ℂ) • g) ((t : ℂ) • g) = 1 := by
      apply real_phase
      simp only [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
      ring
    rw [hPhase, one_smul]
  have hD (t : ℝ) : HasDerivAt f (U t opening) t := by
    have hShift : HasDerivAt (fun b : ℝ => U b S.vac) opening (t-t) := by
      simpa only [sub_self] using hOpening
    have h := QG.Cutoffs.fixedDerivative (unitaryOp (U t)) (hShift.comp_sub_const t t)
    change HasDerivAt (fun s => U t (U (s-t) S.vac)) (U t opening) t at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change f s = U t (U (s-t) S.vac)
    rw [hGroup, show t+(s-t) = s by ring]
  have hf₀ : f 0 = S.vac := by simpa only [f,U,Complex.ofReal_zero,zero_smul] using A.W_zero S B S.vac
  have hLip : LipschitzWith ‖opening‖₊ f := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hD t).differentiableAt)
    intro t
    rw [(hD t).deriv, (U t).nnnorm_map]
  have hMove := hLip.dist_le_mul b 0
  rw [dist_eq_norm, hf₀, Real.dist_eq, sub_zero] at hMove
  calc
    _ ≤ ‖f b - S.vac‖ + ‖(b : ℂ) • opening‖ := norm_sub_le _ _
    _ ≤ ‖opening‖ * |b| + |b| * ‖opening‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add hMove le_rfl
    _ = _ := by ring

/-- Uniform strength coefficient on the physical scaled annular labels. -/
theorem rareReturn_closing_colour_annular_strength {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) {δ M N : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧
      ∀ L, 1 ≤ L →
      ∀ (B : WhiteBasis) {g : Amp}, Amplitude g →
      (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) → normAmp g ≤ L*N →
      ∀ {opening : H.E},
      HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 → ∀ b : ℝ,
      ‖A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening‖ ≤ 2*G L*L^2*|b| := by
  obtain ⟨G,hG,hG₀,hNorm⟩ := strength_opening_norm A S hδ hM hN
  refine ⟨G,hG,hG₀,fun L hL B g hg hBand hNormg opening hOpening b => ?_⟩
  refine (rareReturn_closing_colour_incident_strength A S B hg hOpening b).trans ?_
  have h := hNorm L hL B hg hBand hNormg hOpening
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2 : ℝ)))
    (abs_nonneg b)]

end QG.Scalar.Fields
