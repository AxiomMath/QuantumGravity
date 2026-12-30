import QG.Scalar.Integration.Propagation.RegisteredQuietBand
import QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

/-! V, comparison. One ordinary energy aperture works for all
normalized centres in a compact positive interval. Its complement
is estimated on the original column before the late factors. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Classical Topology

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH
open Boson Recognition Fields QG.Spectral
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private selectedReceiver_linearLabel selectedReceiver_freeLabel
  from QG.Scalar.Integration.Calibration.SelectedReceiverStoneBudget

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {c : Constants} {x : Realized c} {R a b e : ℝ}

def lower (c : Constants) (a : ℝ) := (a/2) * c.length / c.mass

def upper (c : Constants) (b : ℝ) := (2*b) * c.length / c.mass

theorem lower_pos (c : Constants) (ha : 0 < a) : 0 < lower c a :=
  div_pos (mul_pos (half_pos ha) (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))) mass_pos

theorem upper_pos (c : Constants) (hb : 0 < b) : 0 < upper c b :=
  div_pos (mul_pos (by positivity) (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))) mass_pos

private theorem outside (c : Constants) (hL : 0 < R * c.length)
    (ha : 0 < a) (he : e ∈ Icc a b) {t : ℝ}
    (ht : t ∉ aperture c (lower c a) (upper c b) R) :
    a/2 ≤ |t / (R * c.length) - e| := by
  have scale (z : ℝ) : c.mass * (z * c.length / c.mass * R) = z * (R*c.length) := by
    rw [← mul_assoc, mul_div_cancel₀ _ (mass_pos (c := c)).ne']
    ring
  rw [aperture, lower, upper, scale, scale, mem_Icc] at ht
  by_contra! h
  exact ht ⟨(le_div_iff₀ hL).mp (by linarith [he.1, neg_abs_le (t / (R*c.length) - e)]),
    (div_le_iff₀ hL).mp (by linarith [he.1, he.2, le_abs_self (t / (R*c.length) - e)])⟩

private theorem off_read (A : Spectrum H) {v : H.E} {I : Set ℝ} (hI : MeasurableSet I)
    {f : ℝ → ℂ} (hf : Measurable f) {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d)
    (hg : ∀ t, t ∈ I → d ≤ ‖f t‖)
    (hi : Integrable (fun t => ‖f t‖^2) (A.law v))
    (hn : (∫ t, ‖f t‖ ^ 2 ∂A.law v) ≤ M ^ 2) :
    ‖A.P I v‖ ≤ d⁻¹ * M := by
  obtain ⟨w, hw⟩ := graphExists.mp ((A.domain _ hf v).mpr hi)
  have hW := (sq_le_sq₀ (norm_nonneg w) hM).mp ((graphNorm A hf hw).trans_le hn)
  have hdom : ∀ᵐ t ∂A.law v, ‖ind I t‖ ≤ d⁻¹ * ‖f t‖ := by
    filter_upwards with t
    by_cases ht : t ∈ I
    · rw [show ind I t = 1 by simp [ind, ht], norm_one, ← div_eq_inv_mul, le_div_iff₀ hd, one_mul]
      exact hg t ht
    · rw [show ind I t = 0 by simp [ind, ht], norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hd.le) (norm_nonneg _)
  obtain ⟨u, hu, hU⟩ := graphOfDomination (indBB hI).1 hf hw (inv_pos.mpr hd).le hdom
  rw [← boundedInd A hI, graphUnique (graphBounded A (indBB hI) v) hu]
  exact hU.trans (mul_le_mul_of_nonneg_left hW (inv_pos.mpr hd).le)

private theorem second_weight {f : Amp} (hf : Amplitude f)
    (h : Amplitude (weightAmp (labelWeight 2) f)) :
    Amplitude (weightAmp (fun k => c.hbar * ‖k‖) (weightAmp (labelWeight 1) f)) := by
  have hm := (selectedReceiver_linearLabel (c := c) hf 1 h).1
  have he : weightAmp (labelWeight 1) (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) f) =
      Complex.I • weightAmp (fun k => c.hbar * ‖k‖) (weightAmp (labelWeight 1) f) := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have h₀ := amplitude_smul (-Complex.I) hm
  rw [he, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h₀
  exact h₀

variable (S : Sectors x.H) (hF : x.F = S.fock c.hbar)

include hF in
theorem off_aperture (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (E : Shear c) (B : WhiteBasis) {R a b : ℝ},
      1 ≤ R * c.length → 0 < a → ∀ {g : Amp}, Amplitude g → ∀ s : Amp,
      selectedReceiverCenterEnergy E (R*c.length) g ∈ Icc a b →
      (∀ m, Amplitude (weightAmp (labelWeight m) (selectedCutCenter E (R*c.length) g))) →
      ∀ {u : x.H.E}, ∀ hu : selectedCutResidual E S B (R*c.length) g s u ∈
        movingEnergyCore (S.fock c.hbar).energy,
        let F := normAmp (weightAmp (labelWeight (n+1)) (selectedCutCenter E (R*c.length) g))
        let q := (C * F + 2) / (c.length * (a/2))
        ‖x.F.energy.P (aperture c (lower c a) (upper c b) R)ᶜ (E.W S B g (x.F.D s u))‖ ≤
          R⁻¹ ^ n * q ^ n * ‖movingCorePower (S.fock c.hbar).energy n ⟨_, hu⟩‖ := by
  obtain ⟨C, hC, hStone⟩ := selectedReceiver_stoneBudget (c := c) S n
  refine ⟨C, hC, ?_⟩
  intro E B R a b hL ha g hg s he hw u hu F q
  let L := R * c.length
  let f := selectedCutCenter E L g
  let e := selectedReceiverCenterEnergy E L g
  let y := E.W S B g (x.F.D s u)
  let d (t : ℝ) := ((t / L - e : ℝ) : ℂ) ^ n
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hf : Amplitude f :=
    line_valid (dilate_valid (inv_pos.mpr hL₀) (amplitude_add hg (config_valid _))) _
  obtain ⟨X, T, hX, hT, hprice⟩ := hStone hf hw
  have hF₀ : 0 ≤ F := Real.sqrt_nonneg _
  have hm := selectedReceiver_centeredMoment E S B hF hL hg s n (mul_nonneg hC hF₀)
    hf (hw 1) (selectedReceiver_freeLabel hf (hw 1)) (second_weight hf (hw 2))
    hX T hT hprice hu
  have hd : Measurable d := by unfold d; fun_prop
  have hbound := off_read (v := y) x.F.energy
    (show MeasurableSet (aperture c (lower c a) (upper c b) R)ᶜ from measurableSet_Icc.compl)
    hd (by positivity : 0 ≤ ((C * F + 2) / L) ^ n *
      ‖movingCorePower (S.fock c.hbar).energy n ⟨_, hu⟩‖)
    (by positivity : 0 < (a/2)^n) (fun t ht => by
      dsimp only [d]
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (half_pos ha).le (outside c hL₀ ha he ht) n)
    hm.1 hm.2
  refine hbound.trans_eq ?_
  rw [← mul_assoc, ← inv_pow, ← mul_pow, ← mul_pow]
  congr 2
  dsimp only [L, q]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QG.Scalar.Integration.RegisteredQuiet
