import QG.Scalar.Fields.Newton.Spin.NewtonAnnularCoherent
import QG.Scalar.Fields.Newton.Spin.NewtonSpinPair
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct

/-! Coherent spin products on the changed legs and the resulting count pairings. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering FittedCartesianSymmetry

set_option autoImplicit false

/-- The normalized coherent slice is the spectator wave times the
spin product of the indicated amplitude on the changed legs. -/
theorem newton_annular_factor_ae {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ) {f : Amp} (hf : Amplitude f) :
    ⇑((Real.sqrt (((s+j).factorial : ℝ) / s.factorial) : ℂ) •
      trialAnnularFockChangedLegInput F hV s d j (F.expVec f)) =ᵐ[
        (spectatorMeasure V s d).prod (volume : Measure (Shell j))]
      fun z => newtonSpectator V f z.1 • newtonSpinProduct j (newton_indicator_amp hV hf) z.2 := by
  let a : ℂ := Real.sqrt (((s+j).factorial : ℝ) / s.factorial)
  let u := trialAnnularFockChangedLegInput F hV s d j (F.expVec f)
  have hProduct := (Measure.quasiMeasurePreserving_snd (μ := spectatorMeasure V s d)).ae
    (newtonSpinProduct_ae_eq j (newton_indicator_amp hV hf))
  filter_upwards [Lp.coeFn_smul a u, newton_annular_coherent F hV s d j hf, hProduct]
    with z hSmul hSlice hz
  apply PiLp.ext
  intro i
  change (a • u) z i =
    (newtonSpectator V f z.1 • newtonSpinProduct j (newton_indicator_amp hV hf) z.2) i
  rw [hSmul]
  simpa only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hz i, a, u] using hSlice i

private theorem newton_normalized_slice_pair {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (((s+j).factorial : ℂ) / s.factorial) *
      ⟪trialAnnularProjection F hV (s+j) d (F.expVec f),
        trialAnnularProjection F hV (s+j) d (F.expVec g)⟫_ℂ =
      (∫ y, conj (newtonSpectator V f y) * newtonSpectator V g y ∂spectatorMeasure V s d) *
        pairAmp (V.indicator f) (V.indicator g) ^ j := by
  let a : ℝ := ((s+j).factorial : ℝ) / s.factorial
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h := newton_spin_pair (spectatorMeasure V s d) j
    ((Real.sqrt a : ℂ) • trialAnnularFockChangedLegInput F hV s d j (F.expVec f))
    ((Real.sqrt a : ℂ) • trialAnnularFockChangedLegInput F hV s d j (F.expVec g))
    (newtonSpectator V f) (newtonSpectator V g)
    (newtonSpinProduct j (newton_indicator_amp hV hf))
    (newtonSpinProduct j (newton_indicator_amp hV hg))
    (newton_annular_factor_ae F hV s d j hf) (newton_annular_factor_ae F hV s d j hg)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt ha, newton_changed_pair, newtonSpinProduct_inner] at h
  simpa only [a, Complex.ofReal_div, Complex.ofReal_natCast] using h

/-- With no changed legs the spectator pairing is the physical
pairing on the original annular count projection. -/
theorem newton_spectator_pair {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ y, conj (newtonSpectator V f y) * newtonSpectator V g y ∂spectatorMeasure V s d) =
      ⟪trialAnnularProjection F hV s d (F.expVec f),
        trialAnnularProjection F hV s d (F.expVec g)⟫_ℂ := by
  have hs : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  simpa only [Nat.add_zero, div_self hs, pow_zero, one_mul, mul_one] using
    (newton_normalized_slice_pair F hV s d 0 hf hg).symm

/-- The falling factorial in the count pairing extracts the one-body
pairing of the indicated amplitudes on each changed leg. -/
theorem newton_falling_pair {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s d j : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (((s+j).factorial : ℂ) / s.factorial) *
      ⟪trialAnnularProjection F hV (s+j) d (F.expVec f),
        trialAnnularProjection F hV (s+j) d (F.expVec g)⟫_ℂ =
      pairAmp (V.indicator f) (V.indicator g) ^ j *
        ⟪trialAnnularProjection F hV s d (F.expVec f),
          trialAnnularProjection F hV s d (F.expVec g)⟫_ℂ := by
  rw [← newton_spectator_pair F hV s d hf hg]
  exact (newton_normalized_slice_pair F hV s d j hf hg).trans (mul_comm _ _)

end QG.Scalar.Fields
