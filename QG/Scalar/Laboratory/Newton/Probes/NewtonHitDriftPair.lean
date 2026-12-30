import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitShearEnergy

/-! The change in an annular energy pairing under the fitted drift. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private newton_drift_eq_correction from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weight_shiftAmp from QG.Boson.Removal.Spin
open private annular_toEnergy pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The fitted drift changes a real annular energy pairing by at most the
square of the shifted, weighted input norm times the ordinary test norm. -/
theorem newton_hit_drift_pair {c : Constants} (A : Shear c) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f g : Amp},
      Amplitude f → X 2 (toEnergy c f) →
      Amplitude (toEnergy c (responseLargeKickCenterLabel A hL f)) → Annular g →
      |(pairAmp (toEnergy c (responseLargeKickCenterLabel A hL f)) g).re -
        (pairAmp (toEnergy c f) g).re| ≤
          C * ‖shift (xWeight 2 (toEnergy c f))‖ ^ 2 * normAmp g := by
  obtain ⟨D, hD, hShear⟩ := newton_hit_shear_energy A
  have hCoeff : 0 ≤ 3 / c.hbar := div_nonneg (by norm_num) c.quantum.le
  refine ⟨(3 / c.hbar) * D, mul_nonneg hCoeff hD, ?_⟩
  intro L hL f g hf hfEnergy _ hg
  let U := dilationFrame hL
  let u := shift (dilate L f)
  let d := (A.form u).drift (-1 / c.hbar)
  let q := U.symm d
  let p : ℝ := L ^ (2 : ℕ)
  let v := shift (Complex.I • g)
  let w := shift (Complex.I • toEnergy c g)
  have hgEnergy := (annular_toEnergy c hg).1
  have hv := amplitude_smul Complex.I hg.1
  have hw := amplitude_smul Complex.I hgEnergy
  have hEnergyI : toEnergy c (Complex.I • g) = Complex.I • toEnergy c g := by
    funext k i
    simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hEnergyShift : toEnergy c (shiftAmp (Complex.I • g)) =
      shiftAmp (toEnergy c (Complex.I • g)) :=
    weight_shiftAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) (fun k => by rw [norm_neg]) _
  have hTest : frameRep w =ᵐ[volume] toEnergy c (frameRep v) := by
    filter_upwards [shift_rep hv, shift_rep hw] with k hk hr
    change frameRep (shift (Complex.I • toEnergy c g)) k =
      toEnergy c (frameRep (shift (Complex.I • g))) k
    rw [hr, ← hEnergyI, ← hEnergyShift]
    simp only [toEnergy, weightedAmp, hk]
  have hNorm : ‖v‖ ≤ 2 * normAmp g := by
    have h := shift_bound hv
    rw [← ampLp_norm hv, ampLp_smul _ hg.1, norm_smul, Complex.norm_I, one_mul,
      ampLp_norm hg.1] at h
    exact h
  have hDrift : (A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar) = p • d := by
    rw [show L • f = (L : ℂ) • f by rfl, dilate_smul_amp]
    exact A.wick_drift_smul (dilate_valid hL hf) L _
  have hCenter : responseLargeKickCenterLabel A hL f =
      f + ((L⁻¹ : ℝ) : ℂ) • configuration (p • q) := by
    unfold responseLargeKickCenterLabel
    rw [hDrift, map_smul, Complex.ofReal_inv]
  have hInner : ⟪q,w⟫_ℝ = (3 / c.hbar) * A.A u u (U w) := by
    calc
      _ = ⟪d,U w⟫_ℝ := by
        rw [← show U q = d from U.apply_symm_apply d]
        exact (U.inner_map_map q w).symm
      _ = _ := by
        dsimp only [d, u]
        rw [newton_drift_eq_correction, correction_inner]
  have hPair (r : realFrameSpace) :
      ⟪r,w⟫_ℝ = 2 * (pairAmp (configuration r) (toEnergy c g)).re := by
    change ⟪r, shift (Complex.I • toEnergy c g)⟫_ℝ = _
    rw [shift_inner _ hw, pair_smul_right, Complex.I_mul_im]
  have hChange : (pairAmp (toEnergy c (responseLargeKickCenterLabel A hL f)) g).re -
      (pairAmp (toEnergy c f) g).re = (L * (3 / c.hbar) / 2) * A.A u u (U w) := by
    calc
      _ = L⁻¹ * (pairAmp (configuration (p • q)) (toEnergy c g)).re := by
        rw [pair_toEnergy_left, pair_toEnergy_left, hCenter,
          pair_add_left hf (amplitude_smul _ (config_valid _)) hgEnergy]
        simp only [pair_smul_left, Complex.conj_ofReal, Complex.add_re,
          Complex.re_ofReal_mul, add_sub_cancel_left]
      _ = L⁻¹ * (⟪(p • q : realFrameSpace),w⟫_ℝ / 2) := by rw [hPair]; ring
      _ = L⁻¹ * (p * ⟪q,w⟫_ℝ / 2) :=
        congrArg (fun t : ℝ => L⁻¹ * (t / 2)) (real_inner_smul_left q w p)
      _ = _ := by
        rw [hInner]
        dsimp only [p]
        field_simp [hL.ne', c.quantum.ne']
  have hBound := hShear hL hf hfEnergy v w hTest
  let N := ‖shift (xWeight 2 (toEnergy c f))‖ ^ 2
  change |A.A u u (U w)| ≤ D / L * N * ‖v‖ at hBound
  have hScale : 0 ≤ L * (3 / c.hbar) / 2 :=
    div_nonneg (mul_nonneg hL.le hCoeff) (by norm_num)
  rw [hChange, abs_mul, abs_of_nonneg hScale]
  calc
    _ ≤ (L * (3 / c.hbar) / 2) * (D / L * N * ‖v‖) :=
      mul_le_mul_of_nonneg_left hBound hScale
    _ ≤ (L * (3 / c.hbar) / 2) * (D / L * N * (2 * normAmp g)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hNorm (mul_nonneg (div_nonneg hD hL.le) (sq_nonneg _)))
        hScale
    _ = _ := by
      change _ = (3 / c.hbar) * D * N * normAmp g
      field_simp [hL.ne', c.quantum.ne']

end QG.Scalar.Laboratory
