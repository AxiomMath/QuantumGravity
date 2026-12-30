import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSpinEnergy
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! The comoving shear tested against an energy-weighted frame. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredQuiet
open private integral_firstLeg weight_shiftAmp from QG.Boson.Removal.Spin
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The energy test costs the square of the shifted, weighted input norm. -/
theorem newton_hit_shear_energy {c : Constants} (A : Shear c) :
    ∃ D ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp},
      Amplitude f → X 2 (toEnergy c f) →
      ∀ v w : realFrameSpace, frameRep w =ᵐ[volume] toEnergy c (frameRep v) →
      let u := shift (dilate L f)
      |A.A u u (dilationFrame hL w)| ≤
        D / L * ‖shift (xWeight 2 (toEnergy c f))‖ ^ 2 * ‖v‖ := by
  obtain ⟨C, hC, hKernel⟩ := kernel A
  obtain ⟨P, hP, hSpin⟩ := newton_hit_spin_energy c
  let count : ℝ := Fintype.card (Spins 3)
  refine ⟨count * C * P, by positivity, ?_⟩
  intro L hL f hf hfEnergy v w hw u
  obtain ⟨K, hK, hBound, _, hEval⟩ := hKernel hL
  let z := (dilationFrame hL).symm u
  let g := dilate L⁻¹ (frameRep u)
  have hzDilation : dilationFrame hL z = u := (dilationFrame hL).apply_symm_apply _
  have hUndilate (a : Amp) : dilate L⁻¹ (dilate L a) = a := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) a
  have hgShift : g =ᵐ[volume] shiftAmp f := by
    have h := dilate_congr_amp (inv_pos.mpr hL) (shift_rep (dilate_valid hL hf))
    simpa only [g, u, shiftAmp_dilate, hUndilate] using h
  have hgz : g =ᵐ[volume] frameRep z := by
    have h := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_rep hL z)
    simpa only [g, hzDilation, hUndilate] using h
  have hWeightShift : xWeight 2 (toEnergy c (shiftAmp f)) =
      shiftAmp (xWeight 2 (toEnergy c f)) := by
    let energy (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
    let weight (k : Space3) := bracket k ^ 2
    have hEnergyEven (k : Space3) : energy (-k) = energy k := by simp [energy]
    have hWeightEven (k : Space3) : weight (-k) = weight k := by simp [weight, bracket]
    change weightAmp weight (weightAmp energy (shiftAmp f)) =
      shiftAmp (weightAmp weight (weightAmp energy f))
    rw [weight_shiftAmp energy hEnergyEven, weight_shiftAmp weight hWeightEven]
  let s := shift (xWeight 2 (toEnergy c f))
  have hWeighted {a : Amp} (ha : a =ᵐ[volume] shiftAmp f) :
      xWeight 2 (toEnergy c a) =ᵐ[volume] frameRep s := by
    filter_upwards [ha, shift_rep hfEnergy] with k hk hs
    change xWeight 2 (toEnergy c a) k = frameRep (shift (xWeight 2 (toEnergy c f))) k
    rw [hs, ← hWeightShift]
    simp only [xWeight, toEnergy, weightedAmp, hk]
  have hg := hWeighted hgShift
  have hz := hWeighted (hgz.symm.trans hgShift)
  have hgEnergy : X 2 (toEnergy c g) := (amplitude_congr hg).mpr (frameRep_real s).1
  have hzEnergy : X 2 (toEnergy c (frameRep z)) :=
    (amplitude_congr hz).mpr (frameRep_real s).1
  have hgNorm : xNorm 2 (toEnergy c g) = ‖s‖ := (normAmp_congr hg).trans (frame_normAmp s)
  have hzNorm : xNorm 2 (toEnergy c (frameRep z)) = ‖s‖ :=
    (normAmp_congr hz).trans (frame_normAmp s)
  let I (i : Spins 3) :=
    ∫ p, spinTriple (i 0) (i 1) (i 2) (K i) g (toEnergy c (frameRep v)) (frameRep z) p
  have hTerm (i : Spins 3) : |(I i).re| ≤ (C / L) * P * ‖s‖ * ‖v‖ * ‖s‖ := by
    have h := hSpin (i 0) (i 1) (i 2) (div_nonneg hC.le hL.le) (hK i) (hBound i)
      hgEnergy (frameRep_real v).1 hzEnergy
    rw [hgNorm, frame_normAmp, hzNorm] at h
    exact (Complex.abs_re_le_norm _).trans h
  have hEq : 3 * A.A u u (dilationFrame hL w) = ∑ i, (I i).re := by
    have hh := hEval u w z
    rw [A.form_B, hzDilation, A.swap₂] at hh
    calc
      _ = ∑ i : Spins 3, (∫ p, spinTriple (i 0) (i 1) (i 2) (K i) g
          (frameRep w) (frameRep z) p).re := by simpa only [integral_firstLeg, g] using hh
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have h := spinTriple_congr (i 0) (i 1) (i 2) (K i) (f := g) (h := frameRep z)
          EventuallyEq.rfl (hw.fun_comp fun a => a (i 1)) EventuallyEq.rfl
        exact congrArg Complex.re (integral_congr_ae h)
  calc
    _ ≤ |3 * A.A u u (dilationFrame hL w)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    _ = |∑ i, (I i).re| := by rw [hEq]
    _ ≤ ∑ i, |(I i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Spins 3, (C / L) * P * ‖s‖ * ‖v‖ * ‖s‖ :=
      Finset.sum_le_sum fun i _ => hTerm i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count, s]
      ring

end QG.Scalar.Laboratory
