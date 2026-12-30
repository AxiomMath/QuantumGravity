import QG.Scalar.Fields.Returns.Gap.RareReturnBareOpening
import QG.Scalar.Fields.Returns.Gap.RareReturnBareScaling
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPullback

/-! The comoving opening shear pair of the physical Stone column. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private orderedPairTest from QG.Scalar.Fields.Returns.Gap.RareReturnBarePair
open private config_total from QG.Boson.Removal.Extension
open private quadratic_vacuum_graph_two from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

private theorem scalarOnly_lab {f : Amp} (hs : ScalarOnly f) {L : ℝ} (hL : 0 < L) :
    ScalarOnly (L • dilate L f) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hs]
    with k hk
  intro i j
  simp [dilate, hk i j]

/-- The actual scaled bare derivative paired with a total family of coherent
vectors is exactly the canonical comoving shear kernel. -/
theorem rareReturn_bare_opening_coherent {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) {q : H.E}
    (hq : Graph (((A.form (shift (L • dilate L f))).quadraticPart).stoneSpectrum S B).operator S.vac q)
    (u : realFrameSpace) :
    ⟪S.expVec (configuration u), (S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q)⟫_ℂ =
      ∫ p, orderedPairTest (configuration u)
        (rareReturn_openingPairKernel c (rareShearFilter A.cut L) 0 f) p := by
  rw [rareReturn_bare_opening_coherent_lab A S B hL (line_valid (dilate_valid hL hf) L)
    (scalarOnly_lab hs hL) hq, rareReturn_bare_pair_integral_scale c A.cut hL]

/-- A vector realizing the normalized opening shear kernel is the scaled
physical Stone column. Equality follows on the original Fock carrier. -/
theorem rareReturn_bare_opening_eq {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) {q v : H.E}
    (hq : Graph (((A.form (shift (L • dilate L f))).quadraticPart).stoneSpectrum S B).operator S.vac q)
    (h₂ : S.wave 2 v =ᵐ[volume] rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 f)
    (h₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) :
    (S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q) = v := by
  apply eqByTotal (config_total S)
  intro u
  rw [rareReturn_bare_opening_coherent A S B hL hf hs hq,
    rareReturn_pair_coherent S (config_valid u) _ h₂ h₀]

/-- Pullback of the quadratic Stone action under comoving dilation preserves
its pure two-particle vacuum column. -/
theorem rareReturn_bare_opening_support {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    (g : Amp) {q : H.E}
    (hq : Graph (((A.form (shift g)).quadraticPart).stoneSpectrum S B).operator S.vac q)
    (n : ℕ) (hn : n ≠ 2) :
    S.wave n ((S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q)) =ᵐ[volume] 0 := by
  let P := (A.form (shift g)).quadraticPart
  let Q := P.pullback (dilationFrame hL)
  have hLin : Q.L = 0 := rfl
  have hr : Q.r = 0 := rfl
  obtain ⟨q', hq', _, hZero⟩ := quadratic_vacuum_graph_two S B Q hLin hr
  have hEq (t : ℝ) : Q.action S B t S.vac = (S.scaling L).symm (P.action S B t S.vac) := by
    have h := P.action_pullback_dilation S B hL t S.vac
    rw [S.scaling_vac hL] at h
    exact h.symm
  have hp := ((P.stone_action S B).2 _ _).2 hq
  have hDeriv := Cutoffs.fixedDerivative (unitaryOp (S.scaling L).symm) hp
  change HasDerivAt (fun t => (S.scaling L).symm (P.action S B t S.vac))
    ((S.scaling L).symm (Complex.I • q)) 0 at hDeriv
  rw [map_smul] at hDeriv
  have hd : HasDerivAt (fun t => Q.action S B t S.vac) (Complex.I • (S.scaling L).symm q) 0 := by
    simp_rw [hEq]
    exact hDeriv
  have hGraph := ((Q.stone_action S B).2 _ _).1 hd
  rw [map_smul, graphUnique hGraph hq']
  filter_upwards [S.wave_smul n ((-1 / (c.hbar : ℂ)) * Complex.I) q', hZero n hn] with k hs hz
  rw [hs, Pi.smul_apply, hz, Pi.zero_apply, smul_zero]

end QG.Scalar.Fields
