import QG.Scalar.Fields.Newton.Readings.HighSymmetrizedEnergy
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Geometry.Dirichlet.SpatialSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Control of the tangent norm from the rate of the symmetrized energy. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The Hamiltonian terms in the derivative of the symmetrized energy vanish.
The rate is bounded by the remainder in the derivative of the Hessian column. -/
theorem high_energy_rate {t δ : ℝ} {z : ℝ → Amp} {S : ℝ → Amp → Amp}
    (hd : 0 ≤ δ) (hSize : 4 * |t| * δ ≤ 1)
    (hz : ∀ s, SmoothEnergy (z s))
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (S s x))
    (hNear : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x →
      normAmp (S s x - x) ≤ 1 / 4 * normAmp x)
    (hSym : ∀ s ∈ uIcc 0 t, ∀ x y, SmoothEnergy x → SmoothEnergy y →
      (pairAmp (S s x) y).re = (pairAmp x (S s y)).re)
    (hD : ∀ s ∈ uIcc 0 t,
      let v := vectorField (S s (z s))
      HasDerivAt (fun q => ampLp (z q)) (ampLp v) s ∧
        ∃ w : Amp, Amplitude w ∧ normAmp w ≤ δ * normAmp (z s) ∧
          HasDerivAt (fun q => ampLp (S q (z q))) (ampLp (S s v) + ampLp w) s)
    (r s : ℝ) (hr : r ∈ uIcc 0 t) (hs : s ∈ uIcc 0 t) :
    normAmp (z s) ≤ 2 * normAmp (z r) := by
  let N (q : ℝ) := normAmp (z q)
  let A (q : ℝ) := (⟪ampLp (z q), ampLp (S q (z q))⟫_ℂ).re
  have hN (q : ℝ) : 0 ≤ N q := Real.sqrt_nonneg _
  have hzAmp (q : ℝ) : Amplitude (z q) := (amplitude_norm_of_X (hz q 2)).1
  have hSz (q : ℝ) (hq : q ∈ uIcc 0 t) : SmoothEnergy (S q (z q)) := hS q hq (z q) (hz q)
  have hSzAmp (q : ℝ) (hq : q ∈ uIcc 0 t) : Amplitude (S q (z q)) :=
    (amplitude_norm_of_X (hSz q hq 2)).1
  have hA (q : ℝ) (hq : q ∈ uIcc 0 t) : 3 / 4 * (N q)^2 ≤ A q ∧ A q ≤ 5 / 4 * (N q)^2 := by
    have hEq : A q = (pairAmp (z q) (S q (z q))).re :=
      congrArg Complex.re (ampLp_inner (hzAmp q) (hSzAmp q hq))
    have hError : |(pairAmp (S q (z q) - z q) (z q)).re| ≤ 1 / 4 * (N q)^2 := calc
      _ ≤ normAmp (S q (z q) - z q) * N q :=
        (Complex.abs_re_le_norm _).trans (pair_bound (amplitude_sub (hSzAmp q hq) (hzAmp q)) (hzAmp q))
      _ ≤ (1 / 4 * N q) * N q := mul_le_mul_of_nonneg_right (hNear q hq (z q) (hz q)) (hN q)
      _ = _ := by ring
    rw [pair_sub_left (hSzAmp q hq) (hzAmp q) (hzAmp q), Complex.sub_re,
      pair_re_swap (S q (z q)) (z q), ← hEq, pair_norm_sq (hzAmp q),
      ← Complex.ofReal_pow, Complex.ofReal_re] at hError
    have hBounds := abs_le.mp hError
    change -(1 / 4 * (N q)^2) ≤ A q - (N q)^2 ∧
      A q - (N q)^2 ≤ 1 / 4 * (N q)^2 at hBounds
    exact ⟨by linarith only [hBounds.1], by linarith only [hBounds.2]⟩
  have hRate (q : ℝ) (hq : q ∈ uIcc 0 t) :
      ∃ d : ℝ, HasDerivAt A d q ∧ |d| ≤ δ * (N q)^2 := by
    let v := vectorField (S q (z q))
    obtain ⟨hZ, w, hw, hwNorm, hColumn⟩ := hD q hq
    change HasDerivAt (fun u => ampLp (z u)) (ampLp v) q at hZ
    change HasDerivAt (fun u => ampLp (S u (z u))) (ampLp (S q v) + ampLp w) q at hColumn
    have hv : SmoothEnergy v := fun m =>
      (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hSz q hq (m + 1))).1)).1
    have hvAmp : Amplitude v := (amplitude_norm_of_X (hv 2)).1
    have hSvAmp : Amplitude (S q v) := (amplitude_norm_of_X (hS q hq v hv 2)).1
    have hZero : (pairAmp (S q (z q)) v).re = 0 := by
      have hSkew := vectorField_pair_skew (S q (z q)) (S q (z q))
      change (pairAmp (S q (z q)) v).re = -(pairAmp (S q (z q)) v).re at hSkew
      linarith only [hSkew]
    have hFirst : (pairAmp v (S q (z q))).re = 0 := (pair_re_swap v (S q (z q))).trans hZero
    have hSecond : (pairAmp (z q) (S q v)).re = 0 :=
      (hSym q hq (z q) v (hz q) hv).symm.trans hZero
    refine ⟨(pairAmp (z q) w).re, ?_, ?_⟩
    · have hDer := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q (hZ.inner ℂ hColumn)
      change HasDerivAt A
        (⟪ampLp (z q), ampLp (S q v) + ampLp w⟫_ℂ + ⟪ampLp v, ampLp (S q (z q))⟫_ℂ).re q at hDer
      simpa only [inner_add_right, ampLp_inner (hzAmp q) hSvAmp, ampLp_inner (hzAmp q) hw,
        ampLp_inner hvAmp (hSzAmp q hq), Complex.add_re, hFirst, hSecond, zero_add, add_zero] using hDer
    · calc
        _ ≤ N q * normAmp w := (Complex.abs_re_le_norm _).trans (pair_bound (hzAmp q) hw)
        _ ≤ N q * (δ * N q) := mul_le_mul_of_nonneg_left hwNorm (hN q)
        _ = _ := by ring
  exact high_symmetrized_energy hd hSize (fun q _ => hN q) hA hRate r s hr hs

end QG.Scalar.Fields
