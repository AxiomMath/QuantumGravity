import QG.Scalar.Measurements.Area.Synthesis.WhiteCoherent
import QG.Scalar.Measurements.Area.Synthesis.PulledWeyl
import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! A deterministic real white shift and its ordinary Gaussian vacuum column. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Measurements.Area.Synthesis

open private whiteLinear_tendsto from QG.Scalar.Measurements.Area.Synthesis.WhiteLinear
open private gaussian_configuration_expVec from QG.Scalar.Measurements.Area.Synthesis.WhiteCoherent
open private shift_imaginary_configuration from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeTrace
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

private def linearPrefix (b : WhiteBasis) (u : realFrameSpace) (n : ℕ) : Lp ℝ 2 Gaussian.law :=
  Gaussian.wickVector (fun _ _ => 0) (fun i => ⟪b i, u⟫_ℝ) 0 n

private theorem linearPrefix_ae (b : WhiteBasis) (u : realFrameSpace) (n : ℕ) :
    ∀ᵐ y ∂Gaussian.law, linearPrefix b u n y = ∑ i : Fin n, ⟪b i.val, u⟫_ℝ * y i.val := by
  filter_upwards [Gaussian.wickVector_ae (fun _ _ => 0) (fun i => ⟪b i, u⟫_ℝ) 0 n] with y hy
  change Gaussian.wickVector (fun _ _ => 0) (fun i => ⟪b i, u⟫_ℝ) 0 n y = _
  rw [hy]
  simp only [wickPrefix, wickPoly, wickQuad, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, wickLinear, Function.comp_apply, Gaussian.coords]

theorem whiteLinear_add (b : WhiteBasis) (u v : realFrameSpace) :
    whiteLinear b (u + v) = whiteLinear b u + whiteLinear b v := by
  refine tendsto_nhds_unique (whiteLinear_tendsto b (u + v))
    (((whiteLinear_tendsto b u).add (whiteLinear_tendsto b v)).congr fun n => ?_)
  apply Lp.ext
  filter_upwards [linearPrefix_ae b (u + v) n, linearPrefix_ae b u n, linearPrefix_ae b v n,
    Lp.coeFn_add (linearPrefix b u n) (linearPrefix b v n)] with y huv hu hv ha
  change (linearPrefix b u n + linearPrefix b v n) y = linearPrefix b (u + v) n y
  simp only [ha, Pi.add_apply, hu, hv, huv, inner_add_right, add_mul, Finset.sum_add_distrib]

theorem whiteLinear_smul (b : WhiteBasis) (t : ℝ) (u : realFrameSpace) :
    whiteLinear b (t • u) = t • whiteLinear b u := by
  refine tendsto_nhds_unique (whiteLinear_tendsto b (t • u))
    (((whiteLinear_tendsto b u).const_smul t).congr fun n => ?_)
  apply Lp.ext
  filter_upwards [linearPrefix_ae b (t • u) n, linearPrefix_ae b u n,
    Lp.coeFn_smul t (linearPrefix b u n)] with y htu hu hs
  change (t • linearPrefix b u n) y = linearPrefix b (t • u) n y
  simp only [hs, Pi.smul_apply, smul_eq_mul, hu, htu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := real_inner_smul_right (b i.val) u t
  exact (mul_assoc t _ _).symm.trans (congrArg (fun r : ℝ => r * y i.val) he.symm)

theorem whiteLinear_sub_ae (b : WhiteBasis) (u v : realFrameSpace) :
    ∀ᵐ y ∂Gaussian.law, whiteLinear b (u - v) y = whiteLinear b u y - whiteLinear b v y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, whiteLinear_add, whiteLinear_smul, neg_one_smul,
    ← sub_eq_add_neg]
  filter_upwards [Lp.coeFn_sub (whiteLinear b u) (whiteLinear b v)] with y hy
  exact hy

/-- The white amplitude with deterministic real shift `u`. -/
def whiteShiftAmplitude (u : realFrameSpace) : Amp :=
  ((1/2 : ℝ) : ℂ) • (Complex.I • configuration u)

theorem whiteShiftAmplitude_valid (u : realFrameSpace) : Amplitude (whiteShiftAmplitude u) :=
  amplitude_smul _ (amplitude_smul _ (config_valid u))

theorem whiteShiftAmplitude_shift (u : realFrameSpace) : shift (whiteShiftAmplitude u) = u := by
  rw [whiteShiftAmplitude, shift_smul _ (amplitude_smul _ (config_valid _)),
    shift_imaginary_configuration, smul_smul]
  norm_num

theorem whiteShiftAmplitude_dilated_shift {L : ℝ} (hL : 0 < L) (u : realFrameSpace) :
    shift (dilate L (whiteShiftAmplitude u)) = dilationFrame hL u := by
  apply Subtype.ext
  apply frameRep_ext
  exact ((shift_rep (dilate_valid hL (whiteShiftAmplitude_valid u))).trans (by
    rw [shiftAmp_dilate]
    exact dilate_congr_amp hL (by
      have he := (shift_rep (whiteShiftAmplitude_valid u)).symm
      rw [whiteShiftAmplitude_shift u] at he
      exact he))).trans (dilationFrame_rep hL u).symm

theorem gaussian_whiteShift_displacement {K : Hilbert} (S : Sectors K) (b : WhiteBasis)
    (u : realFrameSpace) :
    ∀ᵐ y ∂Gaussian.law, S.gaussian b (S.displacement (whiteShiftAmplitude u) S.vac) y =
      Complex.exp ((whiteLinear b u y : ℂ) / 2 - (‖u‖ : ℂ)^2 / 4) := by
  let z : ℂ := Complex.I / 2
  have hz : z • configuration u = whiteShiftAmplitude u := by
    rw [whiteShiftAmplitude, smul_smul]
    push_cast
    congr 1
    dsimp only [z]
    ring
  have hpair : pairAmp (whiteShiftAmplitude u) (whiteShiftAmplitude u) = (‖u‖ : ℂ)^2 / 4 := by
    rw [← hz, pair_smul_left, pair_smul_right, config_pair, real_inner_self_eq_norm_sq]
    dsimp only [z]
    simp only [map_div₀, Complex.conj_I, map_ofNat, Complex.ofReal_pow]
    linear_combination -((‖u‖ : ℂ)^2 / 4) * Complex.I_sq
  rw [Sectors.vac, S.displacement_vac (whiteShiftAmplitude_valid u), hpair, map_smul, ← hz]
  filter_upwards [gaussian_configuration_expVec (S.fock 1) S (fun _ => rfl) b u z,
    Lp.coeFn_smul (Complex.exp (-((‖u‖ : ℂ)^2 / 4) / 2))
      (S.gaussian b (S.expVec (z • configuration u)))] with y hy hs
  rw [hs, Pi.smul_apply, smul_eq_mul, hy, ← Complex.exp_add]
  congr 1
  dsimp only [z]
  linear_combination ((‖u‖ : ℂ)^2 / 8 - (whiteLinear b u y : ℂ) / 2) * Complex.I_sq

end QG.Scalar.Measurements.Area.Synthesis
