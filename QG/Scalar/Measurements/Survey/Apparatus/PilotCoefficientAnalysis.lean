import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCoefficientJets
import QG.Scalar.Measurements.Survey.Apparatus.PilotSingletonTangent
import QG.Scalar.Laboratory.Controls.WorkingCorrection

/-! Dimension-independent analysis from the synthesis bound of the literal frame. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson ScalarModel.Null Canonical Canonical.Stations Canonical.PilotSettings
  Canonical.StationSources QG.Scalar.Geometry
open ScalarModel.Stations (Record)
open private amplitude_finset_sum pair_finset_sum from QG.Scalar.Laboratory.Controls.WorkingCorrection

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- In the existing Euclidean normalization of the quadrature coefficient
vector, a bound on real synthesis gives the same bound on symplectic analysis. -/
theorem pilotCoordinates_norm_le_of_synthesis {ι : Type} [Fintype ι] (q p : ι → Amp)
    (hq : ∀ i, Amplitude (q i)) (hp : ∀ i, Amplitude (p i))
    {B : ℝ} (hB : 0 ≤ B)
    (synthesisBound : ∀ v, normAmp (synthesis q p v) ≤ B * ‖grazingQuadratureVector v‖)
    {a : Amp} (ha : Amplitude a) :
    ‖grazingQuadratureVector (coordinates q p a)‖ ≤ B * normAmp a := by
  let v := coordinates q p a
  let u (i : ι) (side : Bool) := if side then -v i false else v i true
  let f (i : ι) := u i false • q i + u i true • p i
  have huv : ‖grazingQuadratureVector u‖ = ‖grazingQuadratureVector v‖ := by
    have hSq : ‖grazingQuadratureVector u‖ ^ 2 = ‖grazingQuadratureVector v‖ ^ 2 := by
      rw [grazingQuadratureVector_norm_sq, grazingQuadratureVector_norm_sq]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by simp [u, add_comm])
    nlinarith [norm_nonneg (grazingQuadratureVector u), norm_nonneg (grazingQuadratureVector v)]
  have hf (i : ι) : Amplitude (f i) := by
    apply amplitude_add
    · simpa only [Complex.coe_smul] using amplitude_smul (u i false : ℂ) (hq i)
    · simpa only [Complex.coe_smul] using amplitude_smul (u i true : ℂ) (hp i)
  have hs : Amplitude (synthesis q p u) :=
    amplitude_finset_sum f _ (fun i _ => hf i)
  have hpEq : (pairAmp (synthesis q p u) a).im = ∑ i, (pairAmp (f i) a).im := by
    change (pairAmp (∑ i, f i) a).im = _
    rw [← pair_conj a, pair_finset_sum f _ ha (fun i _ => hf i), map_sum, ← Complex.imCLM_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pair_conj, Complex.imCLM_apply]
  have hEnergy : (pairAmp (synthesis q p u) a).im = ‖grazingQuadratureVector v‖ ^ 2 := by
    rw [hpEq, grazingQuadratureVector_norm_sq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq' : Amplitude ((u i false : ℂ) • q i) := amplitude_smul _ (hq i)
    have hp' : Amplitude ((u i true : ℂ) • p i) := amplitude_smul _ (hp i)
    rw [show f i = (u i false : ℂ) • q i + (u i true : ℂ) • p i by
      simp only [f, Complex.coe_smul], pair_add_left hq' hp' ha, pair_smul_left, pair_smul_left]
    simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, u, v, coordinates, Bool.false_eq_true, ↓reduceIte]
    ring
  have hSq : ‖grazingQuadratureVector v‖ ^ 2 ≤
      (B * normAmp a) * ‖grazingQuadratureVector v‖ := by
    rw [← hEnergy]
    calc
      _ ≤ ‖pairAmp (synthesis q p u) a‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      _ ≤ normAmp (synthesis q p u) * normAmp a := pair_bound hs ha
      _ ≤ (B * ‖grazingQuadratureVector u‖) * normAmp a :=
        mul_le_mul_of_nonneg_right (synthesisBound u) (Real.sqrt_nonneg _)
      _ = _ := by rw [huv]; ring
  change ‖grazingQuadratureVector v‖ ≤ B * normAmp a
  by_cases hZero : ‖grazingQuadratureVector v‖ = 0
  · rw [hZero]
    exact mul_nonneg hB (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero))

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}

/-- The installed coefficient value uses the fixed endpoint synthesis and
the same predicted singleton tangent acting on the original input. -/
theorem pilotTransportedCoefficients_norm_le (S : History → Tangent) (i : Fin 6) (r : Record)
    (E : BumpFrame w) {A B : ℝ} {t : ℝ}
    (hA : TangentBound A (S [(P.z (T.predict i r).val, t)])) (hB : 0 ≤ B)
    (synthesisBound : ∀ v, normAmp (synthesis (E.q (T.K i)) (E.p (T.K i)) v) ≤
      B * ‖grazingQuadratureVector v‖)
    {a : Amp} (ha : Amplitude a) (hNorm : normAmp a ≤ C) :
    ‖grazingQuadratureVector (grazingTransportedCoefficients S T i r E a t)‖ ≤ B * A * C := by
  have hq (j : Fin E.n) : Amplitude (E.q (T.K i) j) := by
    unfold BumpFrame.q
    simpa only [Complex.coe_smul] using
      amplitude_smul (Real.sqrt (c.hbar / T.K i) : ℂ) (amplitude_valid c.quantum ((E.tensor j, 0), 0))
  have hp (j : Fin E.n) : Amplitude (E.p (T.K i) j) := by
    unfold BumpFrame.p
    simpa only [Complex.coe_smul] using
      amplitude_smul (Real.sqrt (c.hbar * T.K i) : ℂ) (amplitude_valid c.quantum (0, E.tensor j, 0))
  let R := S [(P.z (T.predict i r).val, t)]
  obtain ⟨_, hValid⟩ := R.continuous.1
  have hDirect := ((hA.2 a ha).1).trans (mul_le_mul_of_nonneg_left hNorm (zero_le_one.trans hA.1))
  calc
    _ ≤ B * normAmp (R.direct a) :=
      pilotCoordinates_norm_le_of_synthesis _ _ hq hp hB synthesisBound
        ((hValid a ha).1)
    _ ≤ B * (A * C) := mul_le_mul_of_nonneg_left hDirect hB
    _ = _ := by ring

end QG.Scalar.Laboratory.NativePilotAdmission
