import QG.Scalar.Integration.Calibration.SelectedCutGate
import QG.Cosmology.Canonical.Species
import QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate

/-! On a scalar entrance the coherent shear drift is in the tensor
components, so it does not reduce the free-energy gate center. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel Boson QG.Scalar.Fields
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amp_density_integral amp_energy_density from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Scalar parity forces the exact coherent configuration drift to
have zero scalar slot when the cut Weyl label is purely scalar. -/
theorem cutWeyl_scalar_drift_tensor {c : Constants} (E : Shear c) {g : Amp}
    (hg : Amplitude g) (hs : ScalarOnly g) :
    TensorOnly (configuration ((E.form (shift g)).drift (-1 / c.hbar))) := by
  let d := shift g
  let τ : ℝ := -1 / c.hbar
  have hAmp : signAmp g =ᵐ[volume] -g := by
    filter_upwards [hs] with k hk
    funext i
    rcases i with ⟨i, j⟩ | ⟨⟩
    · change signAmp g k (tt i j) = -g k (tt i j)
      have h : signAmp g k (tt i j) = g k (tt i j) := by simp [signAmp, tt, sc]
      rw [h, hk i j, neg_zero]
    · simp [signAmp, sc]
  have hd : signFrame d = -d := by
    rw [show d = shift g from rfl, ← shift_sign hg,
      shift_congr (sign_valid hg) (amplitude_neg hg) hAmp, shift_neg hg]
  have hInvariant (u : realFrameSpace) : (E.form d).L (signFrame u) = (E.form d).L u := by
    have h := E.sign_invariant u d
    change E.A (signFrame u) (signFrame d) (signFrame d) = E.A u d d at h
    rw [hd] at h
    have h' : E.A (signFrame u) d d = E.A u d d := by simpa using h
    rw [E.form_L, E.form_L, E.swap₂ d d (signFrame u), E.swap₁ d (signFrame u) d,
      E.swap₂ d d u, E.swap₁ d u d, h']
  let w := riesz (E.form d).L
  have hwEval (u : realFrameSpace) : ⟪u, w⟫_ℝ = (E.form d).L u := by
    calc
      ⟪u, w⟫_ℝ = ⟪w, u⟫_ℝ := real_inner_comm _ _
      _ = (E.form d).L u := riesz_apply (E.form d).L u
  have hw : signFrame w = w := by
    apply ext_inner_left ℝ
    intro v
    obtain ⟨u, rfl⟩ := signFrame.surjective v
    calc
      ⟪signFrame u, signFrame w⟫_ℝ = ⟪u, w⟫_ℝ := signFrame.inner_map_map u w
      _ = (E.form d).L u := hwEval u
      _ = (E.form d).L (signFrame u) := (hInvariant u).symm
      _ = ⟪signFrame u, w⟫_ℝ := (hwEval (signFrame u)).symm
  have hDrift : signFrame ((E.form d).drift τ) = (E.form d).drift τ := by
    change signFrame ((-τ) • w) = (-τ) • w
    rw [map_smul, hw]
  have hc := config_sign ((E.form d).drift τ)
  rw [hDrift] at hc
  filter_upwards [hc] with k hk
  have h := congrFun hk sc
  change configuration ((E.form d).drift τ) k sc =
    -configuration ((E.form d).drift τ) k sc at h
  linear_combination (1 / 2 : ℂ) * h

private theorem scalar_dilate_smul {f : Amp} (hf : ScalarOnly f) {L : ℝ} (hL : 0 < L)
    (b : ℝ) : ScalarOnly (dilate L (b • f)) := by
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hf]
    with k hk i j
  change (L ^ (3 / 2 : ℝ) : ℝ) * (b • f (L • k) (tt i j)) = 0
  rw [hk i j, smul_zero, mul_zero]

/-- The normalized center splits into the original scalar amplitude
and the exact tensor drift in the comoving coordinates. -/
theorem selectedCutCenter_scalar_split {c : Constants} (E : Shear c)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) :
    let g := dilate L (L • f)
    let a := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
    selectedCutCenter E L g = f + a ∧ TensorOnly a := by
  intro g a
  have hg : Amplitude g := dilate_valid hL (line_valid hf L)
  have ht := cutWeyl_scalar_drift_tensor E hg (scalar_dilate_smul hs hL L)
  refine ⟨?_, ?_⟩
  · rw [selectedCutCenter, cutWeylOrdinaryLabel, dilate_add_amp, smul_add]
    change L⁻¹ • dilate L⁻¹ (dilate L (L • f)) + a = f + a
    rw [show dilate L⁻¹ (dilate L (L • f)) = L • f by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (L • f),
      smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (inv_pos.mpr hL).ne').ae ht] with k hk
    change L⁻¹ • (((L⁻¹ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * configuration ((E.form (shift g)).drift
      (-1 / c.hbar)) (L⁻¹ • k) sc : ℂ) = 0
    rw [hk, mul_zero, smul_zero]

private theorem ordinaryFreeEnergyCenter_eq_normAmp_sq (c : Constants) {f : Amp}
    (hf : Amplitude (toEnergy c f)) :
    ordinaryFreeEnergyCenter c.hbar f = normAmp (toEnergy c f) ^ 2 := by
  rw [← amp_density_integral hf]
  unfold ordinaryFreeEnergyCenter freeEnergyFrequency
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => (amp_energy_density c f k).symm)

/-- The normalized scalar reference contributes the entire original
scalar energy. The coherent drift adds precisely its tensor energy. -/
theorem selectedCutCenter_scalar_energy {c : Constants} (E : Shear c)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f)
    (hfEnergy : Amplitude (toEnergy c f)) :
    let g := dilate L (L • f)
    let a := L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift g)).drift (-1 / c.hbar)))
    Amplitude (toEnergy c a) →
      ordinaryFreeEnergyCenter c.hbar (selectedCutCenter E L g) =
        ordinaryFreeEnergyCenter c.hbar f + ordinaryFreeEnergyCenter c.hbar a := by
  intro g a haEnergy
  obtain ⟨hE, ht⟩ := selectedCutCenter_scalar_split E hL hf hs
  have hF : ScalarOnly (toEnergy c f) := by
    filter_upwards [hs] with k hk i j
    change Real.sqrt (c.hbar * ‖k‖) • f k (tt i j) = 0
    rw [hk i j, smul_zero]
  have hA : TensorOnly (toEnergy c a) := by
    filter_upwards [ht] with k hk
    change a k sc = 0 at hk
    change Real.sqrt (c.hbar * ‖k‖) • a k sc = 0
    rw [hk, smul_zero]
  have hAdd : toEnergy c (f + a) = toEnergy c f + toEnergy c a := by
    funext k i
    exact smul_add (Real.sqrt (c.hbar * ‖k‖)) (f k i) (a k i)
  have hOrth := QG.Canonical.DS.species_orthogonal hF hA
  have hOrth' : pairAmp (toEnergy c a) (toEnergy c f) = 0 := by
    rw [← pair_conj, hOrth, map_zero]
  rw [hE, ordinaryFreeEnergyCenter_eq_normAmp_sq c (hAdd ▸ amplitude_add hfEnergy haEnergy),
    hAdd, ordinaryFreeEnergyCenter_eq_normAmp_sq c hfEnergy,
    ordinaryFreeEnergyCenter_eq_normAmp_sq c haEnergy]
  have hPair : pairAmp (toEnergy c f + toEnergy c a) (toEnergy c f + toEnergy c a) =
      pairAmp (toEnergy c f) (toEnergy c f) + pairAmp (toEnergy c a) (toEnergy c a) := by
    rw [pair_add_left hfEnergy haEnergy (amplitude_add hfEnergy haEnergy),
      pair_add_right hfEnergy haEnergy hfEnergy, pair_add_right hfEnergy haEnergy haEnergy,
      hOrth, hOrth', add_zero, zero_add]
  have h := congrArg Complex.re hPair
  simpa only [pair_norm_sq (amplitude_add hfEnergy haEnergy), pair_norm_sq hfEnergy,
      pair_norm_sq haEnergy, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] using h

end QG.Scalar.Integration
