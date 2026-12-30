import QG.Scalar.Geometry.Flow.AmplitudeTransfer
import QG.Scalar.Geometry.Flow.AmplitudeCurve
import QG.Scalar.Geometry.Flow.WordNorm

/-! Passage from bounded infrared truncations to the full amplitude norm. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private def infraredCut (c : Constants) (N : ℕ) (k : Space3) : ℝ :=
  min ((N : ℝ) * Real.sqrt (c.hbar * ‖k‖)) 1

private def infraredCutAmp (c : Constants) (N : ℕ) (y : Amp) : Amp :=
  weightedAmp y (infraredCut c N)

private theorem toAmp_infraredCutAmp (c : Constants) (N : ℕ) (y : Amp) :
    toAmp c (infraredCutAmp c N y) =
      weightedAmp y (fun k => min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹) := by
  funext k
  let q := Real.sqrt (c.hbar * ‖k‖)
  change q⁻¹ • (min ((N : ℝ) * q) 1 • y k) = min (N : ℝ) q⁻¹ • y k
  rw [smul_smul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_one,
      mul_left_comm, inv_mul_cancel₀ hq, mul_one]

private theorem infraredCut_pair (c : Constants) (N : ℕ) (v w : Amp) :
    (pairAmp (toAmp c (infraredCutAmp c N v)) (toAmp c w)).im =
      (pairAmp (toAmp c v) (toAmp c (infraredCutAmp c N w))).im := by
  apply congrArg Complex.im
  unfold pairAmp
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl (fun i _ => ?_)
  simp only [infraredCutAmp, toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  ring

private theorem infraredCut_bounds (c : Constants) (N : ℕ) (y : Amp) (hy : AmpCore c y) :
    AmpCore c (infraredCutAmp c N y) ∧ normAmp (infraredCutAmp c N y) ≤ normAmp y ∧
      normAmp (toAmp c (infraredCutAmp c N y)) ≤ (N : ℝ) * normAmp y := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hm : Measurable (infraredCut c N) := by unfold infraredCut; fun_prop
  have hb (k : Space3) : |infraredCut c N k| ≤ 1 := by
    unfold infraredCut
    rw [abs_of_nonneg (le_min (mul_nonneg hN (Real.sqrt_nonneg _)) zero_le_one)]
    exact min_le_right _ _
  have hS (m : ℕ) : X m (infraredCutAmp c N y) := by
    let p (k : Space3) := infraredCut c N k * bracket k ^ m
    have hp : Measurable p := by
      unfold p
      exact hm.mul (by unfold bracket; fun_prop)
    have hpb (k : Space3) : |p k| ≤ 1 * bracket k ^ m := by
      have hbr : 0 ≤ bracket k ^ m := pow_nonneg (Real.sqrt_nonneg _) _
      simp only [p, abs_mul, abs_of_nonneg hbr]
      exact mul_le_mul_of_nonneg_right (hb k) hbr
    have he : xWeight m (infraredCutAmp c N y) = weightedAmp y p := by
      funext k
      change bracket k ^ m • (infraredCut c N k • y k) = p k • y k
      rw [smul_smul]
      exact congrArg (fun s : ℝ => s • y k) (mul_comm _ _)
    rw [X, he]
    exact (weighted_amplitude_of_X (hy.1 m) hp hpb).1
  have hbounded := weighted_amplitude_of_X (hy.1 0) hm
    (fun k => by simpa only [pow_zero, mul_one] using hb k)
  have hq : Measurable (fun k : Space3 => min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹) := by fun_prop
  have hqb (k : Space3) : |min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹| ≤ (N : ℝ) * bracket k ^ 0 := by
    rw [abs_of_nonneg (le_min hN (inv_nonneg.mpr (Real.sqrt_nonneg _))), pow_zero, mul_one]
    exact min_le_left _ _
  have hto := weighted_amplitude_of_X (hy.1 0) hq hqb
  rw [xNorm_zero_eq_normAmp] at hto hbounded
  rw [AmpCore, toAmp_infraredCutAmp]
  exact ⟨⟨hS, hto.1⟩, (by simpa only [infraredCutAmp, one_mul] using hbounded.2), hto.2⟩

/-- The sharp bound for infrared truncations passes to the full physical
amplitude without increasing the norm constant. -/
theorem amplitude_transfer_full (c : Constants) {T U : Amp → Amp} {C : ℝ} (hC : 0 < C)
    (hT : ∀ y, AmpCore c y → AmpCore c (T y) ∧ normAmp (T y) ≤ C * normAmp y)
    (hU : ∀ y, AmpCore c y → AmpCore c (U y) ∧ normAmp (U y) ≤ C * normAmp y)
    (hs : ∀ v w, AmpCore c v → AmpCore c w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    (v : Amp) (hv : AmpCore c v) : normAmp (toAmp c (T v)) ≤ C * normAmp (toAmp c v) := by
  apply amplitude_bound_of_truncations c ((hT v hv).1.1 0)
  intro N
  rw [← toAmp_infraredCutAmp]
  exact amplitude_transfer c hC (Nat.cast_nonneg N) hT hU
    (infraredCut_bounds c N) hs (infraredCut_pair c N) v hv

end QG.Scalar.Geometry
