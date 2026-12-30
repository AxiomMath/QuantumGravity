import QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic
import QG.Boson.Gaussian.Characters
import QG.Boson.LabelBounds

/-! Gaussian probe conjugation and its exact weighted norm on the incident amplitudes. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Scalar.Laboratory
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {n : ℕ} {H : Hilbert}

/-- The imaginary half-rotation of a finite real combination of incident amplitudes. -/
def stationWickProbe (g : Fin n → Amp) (x : Fin n → ℝ) : Amp :=
  (-Complex.I / 2) • (∑ j, x j • g j)

private theorem stationWickProbe_sum_valid (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j))
    (x : Fin n → ℝ) (s : Finset (Fin n)) : Amplitude (∑ j ∈ s, x j • g j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_amplitude
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, ← Complex.coe_smul]
    exact amplitude_add (amplitude_smul (x j : ℂ) (hg j)) ih

theorem stationWickProbe_valid (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j))
    (x : Fin n → ℝ) : Amplitude (stationWickProbe g x) :=
  amplitude_smul _ (stationWickProbe_sum_valid g hg x Finset.univ)

private theorem stationWickProbe_pair_im (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j))
    (x : Fin n → ℝ) {f : Amp} (hf : Amplitude f) :
    (pairAmp (stationWickProbe g x) f).im = (∑ j, (pairAmp (g j) f).re * x j) / 2 := by
  have hsum (s : Finset (Fin n)) :
      pairAmp (∑ j ∈ s, x j • g j) f = ∑ j ∈ s, (x j : ℂ) * pairAmp (g j) f := by
    induction s using Finset.induction_on with
    | empty => simp [pairAmp]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← Complex.coe_smul,
        pair_add_left (amplitude_smul (x j : ℂ) (hg j)) (stationWickProbe_sum_valid g hg x s) hf,
        pair_smul_left, Complex.conj_ofReal, ih]
  have hcoeff : conj (-Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    simp [div_eq_mul_inv, mul_comm, map_ofNat]
  rw [stationWickProbe, pair_smul_left, hcoeff, mul_assoc, hsum]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, add_zero, Complex.re_sum, Complex.mul_re, sub_zero]
  rw [show (∑ j, x j * (pairAmp (g j) f).re) = ∑ j, (pairAmp (g j) f).re * x j from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

theorem stationWickProbe_conjugate (V : FaceWickCubic) (hbar : ℝ) (S : Sectors H)
    (b : WhiteBasis) (g : Fin n → Amp) (hg : ∀ j, Amplitude (g j)) (x : Fin n → ℝ)
    {f : Amp} (hf : Amplitude f) (z : H.E) :
    let U := V.weyl hbar S b (stationWickProbe g x)
    U (V.weyl hbar S b f (U.symm z)) =
      gaussChar (fun j => (pairAmp (g j) f).re) x • V.weyl hbar S b f z := by
  let p := stationWickProbe g x
  let U := V.weyl hbar S b p
  let χ := gaussChar (fun j => (pairAmp (g j) f).re) x
  have hp : Amplitude p := stationWickProbe_valid g hg x
  have hIm : (pairAmp p f).im = (∑ j, (pairAmp (g j) f).re * x j) / 2 :=
    stationWickProbe_pair_im g hg x hf
  have hSwap : (pairAmp f p).im = -(pairAmp p f).im := by
    rw [← pair_conj p f, Complex.conj_im]
  have hPhase : ordinaryPhase p f = χ * ordinaryPhase f p := by
    simp only [χ, ordinaryPhase, gaussChar, ← Complex.exp_add, hSwap, hIm]
    congr 1
    push_cast
    ring
  change U (V.weyl hbar S b f (U.symm z)) = χ • V.weyl hbar S b f z
  calc
    _ = ordinaryPhase p f • V.weyl hbar S b (p + f) (U.symm z) :=
      V.weyl_mul hbar S b hp hf (U.symm z)
    _ = χ • V.weyl hbar S b f (U (U.symm z)) := by
      change _ = χ • V.weyl hbar S b f (V.weyl hbar S b p (U.symm z))
      rw [V.weyl_mul hbar S b hf hp, add_comm f p, smul_smul, ← hPhase]
    _ = _ := by rw [U.apply_symm_apply]

theorem stationWickProbe_weightAmp (W : Space3 → ℝ) (g : Fin n → Amp) (x : Fin n → ℝ) :
    weightAmp W (stationWickProbe g x) =
      (-Complex.I / 2) • (∑ j, x j • weightAmp W (g j)) := by
  funext k i
  simp only [stationWickProbe, weightAmp, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]
  calc
    _ = (-Complex.I / 2) * ((W k : ℂ) * (∑ j, (x j : ℂ) * g j k i)) := mul_left_comm _ _ _
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem stationWickProbe_weighted_norm (W : Space3 → ℝ) (g : Fin n → Amp) (x : Fin n → ℝ) :
    normAmp (weightAmp W (stationWickProbe g x)) =
      (1 / 2 : ℝ) * normAmp (∑ j, x j • weightAmp W (g j)) := by
  rw [stationWickProbe_weightAmp, normAmp, pair_smul_left, pair_smul_right, ← mul_assoc,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_div, norm_neg, Complex.norm_I]
  norm_num

end QG.Scalar.Measurements.Stations
