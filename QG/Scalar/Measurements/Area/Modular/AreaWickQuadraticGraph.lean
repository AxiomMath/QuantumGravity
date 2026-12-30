import QG.Scalar.Measurements.Area.Modular.AreaWickRemovalColumn
import QG.Scalar.Measurements.Area.Modular.AreaWickScaledAffine
import QG.Scalar.Fields.Returns.Closing.RareReturnWickKernel

/-! Graph prices of the actual Wick quadratic on the common number and energy scale. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Fields
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-- A radial weighted label price is unchanged by moving the literal shift
into the comoving coordinates, up to the norm-two real shift. -/
theorem areaWick_comoving_shift_labelWeight {L : ℝ} (hL : 0 < L) {f : Amp}
    (hf : Amplitude f) (m : ℕ) (hW : Amplitude (weightAmp (labelWeight m) f)) :
    let u := dilate L⁻¹ (frameRep (shift (dilate L f)))
    Amplitude (weightAmp (labelWeight m) u) ∧
      normAmp (weightAmp (labelWeight m) u) ≤ 2 * normAmp (weightAmp (labelWeight m) f) := by
  dsimp only
  have he := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
  rw [shiftAmp_dilate, show dilate L⁻¹ (dilate L (shiftAmp f)) = shiftAmp f from
    by simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (shiftAmp f)] at he
  have hEq := he.trans (shift_rep hf).symm
  have hEqW : weightAmp (labelWeight m) (dilate L⁻¹ (frameRep (shift (dilate L f)))) =ᵐ[volume]
      weightAmp (labelWeight m) (frameRep (shift f)) :=
    hEq.mono fun k hk => by simp only [weightAmp,hk]
  obtain ⟨hh, hNorm⟩ := weighted_shift_bound (labelWeight m)
    (fun k => by simp [labelWeight]) hf hW
  exact ⟨amplitude_congr hEqW.symm hh, (norm_congr hEqW).trans_le hNorm⟩

private theorem areaAmp_component_sq_le {f : Amp} (hf : Amplitude f) (a : Component) :
    ∫ k : Space3, ‖f k a‖^2 ≤ normAmp f ^ 2 := by
  have hnorm : (pairAmp f f).re = normAmp f ^ 2 := by rw [pair_norm_sq hf, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hnorm, pairAmp, ← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hf hf)]
  apply integral_mono ((hf.1 a).integrable_norm_pow (by decide)) (amplitude_integrable hf hf).re
  intro k
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  have h (i : Component) : (conj (f k i) * f k i).re = ‖f k i‖^2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [h]
  exact Finset.single_le_sum (f := fun i => ‖f k i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ a)

private theorem areaWick_costPlane_memLp {F : MomentumPair → ℂ} {m : ℕ}
    (hF : AEStronglyMeasurable F (volume : Measure MomentumPair))
    (hCost : MemLp (costPlane m F) 2 volume) : MemLp F 2 volume := by
  refine hCost.norm.mono' hF (ae_of_all _ fun p => ?_)
  have hw (k : Space3) : 1 ≤ (1+‖k‖)^m * removalWeight k := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    unfold removalWeight
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  have hwp (k : Space3) : 0 ≤ (1+‖k‖)^m * removalWeight k := zero_le_one.trans (hw k)
  unfold costPlane
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hwp p.1), Real.norm_of_nonneg (hwp p.2)]
  exact (le_mul_of_one_le_right (norm_nonneg _) (hw _)).trans
    (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (hwp _)) (hw _))

/-- The literal comoving Wick quadratic has fixed-order graph control on
any of the ordinary power scales on the same sectors, including
`jointEnergy 1 1`. The coefficient only uses the original weighted
incident amplitude at an explicit finite order. -/
theorem areaWick_quadratic_graphControl {H : Hilbert} {c : Constants} {h : ℝ}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) {E : Spectrum H}
    (hh : 0 < h) (hE : PowerScale S h E) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ {L : ℝ} (hL : 1 ≤ L) {f : Amp}, Amplitude f →
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        ((A.form (shift (dilate L f))).quadraticPart.pullback
          (dilationFrame (zero_lt_one.trans_le hL))).GraphControl S B E
          (fun m => C m * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L *
            normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)) := by
  obtain ⟨s, hs, hw⟩ := hE.inverse
  let G := graphInverse E
  choose C hC hReal using fun m => realizes_weighted_plane S hh hs G
    (graphInverse_self hE.nonnegative) hw m
  obtain ⟨J, K, hJ, hMeas, _, hKernel, _, hZero, hEval⟩ := rareReturn_supported_shear A
  let D (m : ℕ) : ℝ := 24576 * Real.pi * J^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))
  have hD (m : ℕ) : 0 < D m := by dsimp [D]; positivity [Real.pi_pos]
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => 6 * n * C m * Real.sqrt (D (m+1)), fun m => by positivity [hC m, hD (m+1)], ?_⟩
  intro L hL f hf hfW m
  let d := shift (dilate L f)
  have hL₀ := zero_lt_one.trans_le hL
  let a := dilate L⁻¹ (frameRep d)
  have ha : Amplitude a := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  let F (i : Spins 3) := firstLeg (i 0) (rareReturn_dilatedShell L (fun k => K k i)) a
  let P := (A.form d).quadraticPart.pullback (dilationFrame hL₀)
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ p, F i p * frameRep u p.1 (i 1) *
    frameRep v p.2 (i 2)).re : ℂ)
  have hP (u v : realFrameSpace) : P.B u v = 3 * (∑ i, W i u v).re := by
    change (A.form d).B (dilationFrame hL₀ u) (dilationFrame hL₀ v) = _
    rw [A.form_B, hEval, Complex.re_sum, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      simp only [W, Complex.ofReal_re, F, a]
      rw [rareReturn_dilated_pair_symbol hL₀ (fun k => K k i) (i 0) (i 1) (i 2) (frameRep d) u v]
  have hComp (u v : realFrameSpace) : (3 : ℂ) * (∑ i, W i u v) = (P.B u v : ℂ) := by
    rw [hP, Complex.re_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]
    simp only [W, Complex.ofReal_re]
  let R := Real.sqrt (D (m+1)) * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L
  let M := normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨hAWeight, hAWeightNorm⟩ := areaWick_comoving_shift_labelWeight hL₀ hf _ (hfW (2*(m+1)+1))
  have hR₂ : R^2 = D (m+1) * (1 + Real.log L)^(2*(m+1)+5) / L^2 := by
    dsimp only [R]
    rw [div_pow, mul_pow, Real.sq_sqrt (hD _).le, Real.sq_sqrt (by positivity [Real.log_nonneg hL])]
  have hEstimate (i : Spins 3) := areaWick_outgoing_removal_bound A.cut hJ.le hMeas hKernel hZero hL ha (m+1) hAWeight i
  have hW (i : Spins 3) : Realizes S G m
      (fun u v => W i u u + -2 * W i u v + W i v v) (C m * (2 * R * M)) := by
    obtain ⟨hi,hb⟩ := hEstimate i
    change MemLp (costPlane (m+1) (F i)) 2 volume at hi
    refine hReal m (i 1) (i 2) (F i) (2*R*M) (by positivity) ?_ hi ?_
    · exact areaWick_costPlane_memLp (firstLeg_meas _ (rareReturn_dilatedShell_measurable L (hMeas i)) ha) hi
    · refine hb.trans ?_
      rw [← hR₂]
      have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAWeightNorm 2
      refine (mul_le_mul_of_nonneg_left ((areaAmp_component_sq_le hAWeight (i 0)).trans hSq) (sq_nonneg R)).trans_eq ?_
      dsimp only [M]
      ring
  have hSum := (realizes_sum (fun i : Spins 3 => hW i)).smul (-3)
  simp only [Finset.sum_const, nsmul_eq_mul, norm_neg, Complex.norm_ofNat] at hSum
  have hSymbol (u v : realFrameSpace) :
      (P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u) =
        (-3) * ∑ i : Spins 3, (W i u u + -2 * W i u v + W i v v) := by
    have hr : P.r = 0 := rfl
    have hLin : P.L = 0 := by simp [P, WickForm.pullback, WickForm.quadraticPart]
    simp only [hr, hLin, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub,
      Finset.sum_add_distrib, ← Finset.mul_sum, map_sub, sub_apply]
    rw [P.symm v u]
    push_cast
    linear_combination hComp v v - 2 * hComp u v + hComp u u
  have hBoundEq : 3 * (n * (C m * (2 * R * M))) =
      6 * n * C m * Real.sqrt (D (m+1)) * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L * M := by
    dsimp only [R]
    ring
  change Realizes S G m _ (3 * (n * (C m * (2 * R * M)))) at hSum
  rw [hBoundEq] at hSum
  refine extend_realization (X := P.stoneSpectrum S B) hh hE.nonnegative (hE.core zero_le_one) hSum ?_
  intro v
  obtain ⟨y,hy,hCoeff⟩ := P.coherent_graph S B v
  exact ⟨y,hy,fun u => by rw [hCoeff, hSymbol]⟩

end QG.Scalar.Laboratory
