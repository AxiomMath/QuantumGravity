import QG.Scalar.Measurements.Area.Modular.AreaWickComovingHalfGraph
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! Annular approximation in the ordinary momentum norm and closure of the joint half graph. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Laboratory

open private undoWeight undoWeight_annular xWeight_undoWeight from QG.Scalar.Fields.Reconstruction.ReadingBasis

private theorem areaWick_xWeight_zero (f : Amp) : xWeight 0 f = f := by
  funext k
  simp [xWeight, weightedAmp]

private theorem areaWick_regular_approximation {f : Amp} (hf : Amplitude f) (hX : X 2 f) :
    ∃ g : ℕ → Amp, (∀ i, Annular (g i) ∧ X 2 (g i) ∧
      normAmp (xWeight 2 (g i)) ≤ normAmp (xWeight 2 f) + 1) ∧
      Tendsto (fun i => ampLp (g i)) atTop (𝓝 (ampLp f)) := by
  let h := xWeight 2 f
  choose a ha hd using fun i : ℕ =>
    annular_approx_amp hX (ε := ((i : ℝ) + 1)⁻¹) (by positivity)
  let g (i : ℕ) := undoWeight (a i)
  have hg (i : ℕ) : Annular (g i) := undoWeight_annular (ha i)
  have hx (i : ℕ) : xWeight 2 (g i) = a i := xWeight_undoWeight _
  have haN (i : ℕ) : normAmp (a i) ≤ normAmp h + 1 := by
    have h₁ : ‖ampLp (a i)‖ ≤ ‖ampLp h‖ + ‖ampLp h - ampLp (a i)‖ := by
      rw [norm_sub_rev]
      exact norm_le_insert' _ _
    rw [ampLp_norm (ha i).1, ampLp_norm hX, ← ampLp_sub hX (ha i).1,
      ampLp_norm (amplitude_sub hX (ha i).1)] at h₁
    have hCut : ((i : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
    exact h₁.trans (by linarith [((hd i).le.trans hCut)])
  refine ⟨g, fun i => ⟨hg i, ?_, ?_⟩, ?_⟩
  · unfold X
    rw [hx]
    exact (ha i).1
  · rw [hx]
    exact haN i
  apply (ampLp_tendsto (fun i => (hg i).1) hf).mpr
  have hDom (i : ℕ) : normAmp (g i - f) ≤ ((i : ℝ) + 1)⁻¹ := by
    have he : xWeight 2 (g i - f) = a i - h := by
      rw [← hx i]
      funext k
      exact smul_sub _ _ _
    have hh : X 2 (g i - f) := by
      unfold X
      rw [he]
      exact amplitude_sub (ha i).1 hX
    have han : normAmp (a i - h) = normAmp (h - a i) := by
      rw [← ampLp_norm (amplitude_sub (ha i).1 hX), ampLp_sub (ha i).1 hX,
        norm_sub_rev, ← ampLp_sub hX (ha i).1, ampLp_norm (amplitude_sub hX (ha i).1)]
    have hCost := (QG.Scalar.Geometry.lower_X (by decide : (0 : ℕ) ≤ 2) hh).2
    rw [xNorm, xNorm, areaWick_xWeight_zero, he, han] at hCost
    exact hCost.trans (hd i).le
  exact squeeze_zero (fun _ => Real.sqrt_nonneg _) hDom
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))

private theorem areaWick_comoving_column_tendsto {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {L : ℝ} (hL : 0 < L)
    {f : Amp} {g : ℕ → Amp} (hf : Amplitude f) (hg : ∀ n, Amplitude (g n))
    (h : Tendsto (fun n => ampLp (g n)) atTop (𝓝 (ampLp f))) :
    Tendsto (fun n => areaComovingWeylDefect A S B L (g n)) atTop
      (𝓝 (areaComovingWeylDefect A S B L f)) := by
  have hgD (n : ℕ) := dilate_valid hL (hg n)
  have hfD := dilate_valid hL hf
  have hd : Tendsto (fun n => ampLp (dilate L (g n))) atTop (𝓝 (ampLp (dilate L f))) := by
    apply (ampLp_tendsto hgD hfD).mpr
    apply ((ampLp_tendsto hg hf).mp h).congr
    intro n
    have he : dilate L (g n - f) = dilate L (g n) - dilate L f := by
      funext p i
      simp [dilate, mul_sub]
    rw [← he]
    simp only [normAmp, dilate_pair hL]
  exact ((S.scaling L).symm.continuous.tendsto _).comp
    ((A.W_tendsto S B hgD hfD hd S.vac).sub (S.displacement_tendsto hgD hfD hd S.vac))

private theorem areaWick_halfGraph_of_uniform_limit {H : Hilbert}
    (E : Spectrum H) (hE : E.nonnegative) {v : ℕ → H.E} {w : H.E}
    (hLim : Tendsto v atTop (𝓝 w)) {C : ℝ} (h : ∀ n, E.graphBound (1/2) (v n) C) :
    E.graphBound (1/2) w C := by
  have hp : (0 : ℝ) ≤ 1/2 := by norm_num
  apply graphBound_of_displacementPowerCuts E hE hp
  intro n _
  have hT := ((displacementPowerCut E (1/2) n).continuous.tendsto _).comp hLim
  apply le_of_tendsto hT.norm
  refine Eventually.of_forall fun m => ?_
  obtain ⟨z, hz, hzN⟩ := h m
  exact (displacementPowerCut_norm_le E hE hp n hz).trans hzN

end QG.Scalar.Laboratory
