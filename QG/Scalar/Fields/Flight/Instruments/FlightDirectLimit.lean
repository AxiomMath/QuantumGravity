import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Strong convergence of direct symplectic tangents from strong convergence of their inverses. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open Geometry.DifferenceProof (mapValid mapSub normCongr pairSelfRe)

set_option autoImplicit false

theorem flight_direct_limit {U : ℕ → Tangent} {T : Tangent} {M : ℝ}
    (hBound : ∀ n a, Amplitude a → normAmp ((U n).inverse a) ≤ M * normAmp a)
    (hInv : ∀ a, Amplitude a → Tendsto (fun n => ampLp ((U n).inverse a))
      atTop (𝓝 (ampLp (T.inverse a))))
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (h : Tendsto (fun n => ampLp (f n)) atTop (𝓝 (ampLp g))) :
    Tendsto (fun n => ampLp ((U n).direct (f n))) atTop (𝓝 (ampLp (T.direct g))) := by
  have hDirect (n : ℕ) (a : Amp) (ha : Amplitude a) :
      normAmp ((U n).direct a) ≤ M * normAmp a := by
    let d := (U n).direct a
    let z := Complex.I • d
    have hd : Amplitude d := mapValid (U n).continuous.1 ha
    have hz : Amplitude z := amplitude_smul Complex.I hd
    have hzNorm : normAmp z = normAmp d := by
      rw [← ampLp_norm hz, ← ampLp_norm hd]
      change ‖ampLp (Complex.I • d)‖ = ‖ampLp d‖
      rw [ampLp_smul Complex.I hd, norm_smul, Complex.norm_I, one_mul]
    have hzInv := mapValid (U n).continuous.2 hz
    have hPair := (U n).symplectic a ((U n).inverse z) ha hzInv
    rw [realFrame_pair_congr EventuallyEq.rfl ((U n).onto z hz).1] at hPair
    change normAmp d ≤ M * normAmp a
    rcases eq_or_ne (normAmp d) 0 with hZero | hNonzero
    · rw [hZero]
      exact (Real.sqrt_nonneg _).trans (hBound n a ha)
    have hPos : 0 < normAmp d := lt_of_le_of_ne (Real.sqrt_nonneg _) hNonzero.symm
    apply (mul_le_mul_iff_left₀ hPos).mp
    calc
      normAmp d * normAmp d = (pairAmp d z).im := by
        change normAmp d * normAmp d = (pairAmp d (Complex.I • d)).im
        rw [pair_smul_right, Complex.I_mul_im, pairSelfRe hd, pow_two]
      _ = (pairAmp a ((U n).inverse z)).im := hPair
      _ ≤ ‖pairAmp a ((U n).inverse z)‖ := Complex.im_le_norm _
      _ ≤ normAmp a * normAmp ((U n).inverse z) := pair_bound ha hzInv
      _ ≤ normAmp a * (M * normAmp z) :=
        mul_le_mul_of_nonneg_left (hBound n z hz) (Real.sqrt_nonneg _)
      _ = (M * normAmp a) * normAmp d := by
        rw [hzNorm]
        ac_rfl
  let target := T.direct g
  have hTarget : Amplitude target := mapValid T.continuous.1 hg
  have hPreimage (n : ℕ) : Amplitude ((U n).inverse target) :=
    mapValid (U n).continuous.2 hTarget
  have hInverse : Tendsto (fun n => ampLp ((U n).inverse target)) atTop (𝓝 (ampLp g)) := by
    rw [← ampLp_congr (mapValid T.continuous.2 hTarget) hg (T.onto g hg).2]
    exact hInv target hTarget
  let residual (n : ℕ) := f n - (U n).inverse target
  have hResidual (n : ℕ) : Amplitude (residual n) := amplitude_sub (hf n) (hPreimage n)
  have hResidualLimit : Tendsto (fun n => ampLp (residual n)) atTop (𝓝 (ampLp 0)) := by
    simp_rw [residual, ampLp_sub (hf _) (hPreimage _)]
    simpa only [ampLp_zero, sub_self] using h.sub hInverse
  have hUpper : Tendsto (fun n => M * normAmp (residual n)) atTop (𝓝 0) := by
    have hNorm := (ampLp_tendsto hResidual zero_amplitude).mp hResidualLimit
    simpa only [sub_zero, mul_zero] using hNorm.const_mul M
  apply (ampLp_tendsto (fun n => mapValid (U n).continuous.1 (hf n)) hTarget).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => Real.sqrt_nonneg _) ?_
  intro n
  have hSubtract : (U n).direct (residual n) =ᵐ[volume] (U n).direct (f n) - target := by
    refine (mapSub (U n).continuous.1 (hf n) (hPreimage n)).trans ?_
    exact EventuallyEq.rfl.sub ((U n).onto target hTarget).1
  exact (normCongr hSubtract).symm.trans_le (hDirect n (residual n) (hResidual n))

end QG.Scalar.Fields
