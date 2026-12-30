import QG.Scalar.Fields.Flight.Time.FlightFrameTimeNegative
import QG.Scalar.Geometry.Flow.ReadingJetWords

/-! Negative-order bounds for linear maps that control spatial words. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

set_option autoImplicit false

open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

local notation "Phase" => Canonical.BH.RegularFlow.Phase

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

theorem flight_frame_time_negative_price (c : Constants) (j : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ (L : Phase →L[ℝ] FourierLp) {C : ℝ}, 0 ≤ C →
    (∀ n ≤ 2*(j+4), ∀ a : Fin n → Axis, ∀ v, SmoothEnergy v →
      ‖L (coordinates 2 (spatialWord a v))‖ ≤ C * xNorm 2 v) →
    ∀ {v : Amp}, AmpCore c v →
      ‖L (coordinates 2 v)‖ ≤ D * C *
        normAmp (weightedAmp (toAmp c v) (fun k => (bracket k)⁻¹ ^ (j+1))) := by
  let N := j+4
  refine ⟨(4 : ℝ)^N * Real.sqrt c.hbar, by positivity, ?_⟩
  intro L C hC hWords
  have hCompose (m n : ℕ) (z : Amp) : xWeight m (xWeight n z) = xWeight (m+n) z := by
    funext k
    simp only [xWeight, weightedAmp, smul_smul, pow_add]
  have hElliptic (z : Amp) :
      xWeight 2 z = z - ∑ i : Axis, spatialAxis i (spatialAxis i z) := by
    funext k a
    have hNorm : ‖k‖^2 = ∑ i : Axis, (k i)^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ) k
    have hBracket : bracket k ^ 2 = 1 + ∑ i : Axis, (k i)^2 := by
      rw [bracket, Real.sq_sqrt (by positivity), hNorm]
    have hSecond (i : Axis) :
        spatialAxis i (spatialAxis i z) k a = -((k i : ℂ)^2 * z k a) := by
      simp only [spatialAxis]
      calc
        _ = Complex.I ^ 2 * ((k i : ℂ)^2 * z k a) := by ring
        _ = _ := by rw [Complex.I_sq, neg_one_mul]
    simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, hBracket,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_pow,
      Pi.sub_apply, Finset.sum_apply, hSecond, Finset.sum_neg_distrib, sub_neg_eq_add,
      add_mul, one_mul, Finset.sum_mul]
  have hPower : ∀ n d : ℕ, 2*n+d ≤ 2*N → ∀ (a : Fin d → Axis) (z : Amp), SmoothEnergy z →
      ‖L (coordinates 2 (spatialWord a (xWeight (2*n) z)))‖ ≤ (4 : ℝ)^n * (C * xNorm 2 z) := by
    intro n
    induction n with
    | zero =>
      intro d hd a z hz
      have hZero : xWeight 0 z = z := by funext k; simp only [xWeight, weightedAmp, pow_zero, one_smul]
      simpa only [Nat.mul_zero, hZero, pow_zero, one_mul] using
        hWords d (by simpa only [Nat.mul_zero, zero_add] using hd) a z hz
    | succ n ih =>
      intro d hd a z hz
      let y := xWeight (2*n) z
      let terms (i : Axis) := spatialWord (Fin.snoc (Fin.snoc a i) i) y
      have hy : SmoothEnergy y := fun m => by
        change Amplitude (xWeight m (xWeight (2*n) z))
        rw [hCompose]
        exact hz _
      have hSplit :
          spatialWord a (xWeight (2*(n+1)) z) = spatialWord a y - ∑ i, terms i := by
        rw [show 2*(n+1) = 2+2*n by omega, ← hCompose, hElliptic, spatialWord_sub,
          spatialWord_sum]
        simp only [terms, y, spatialWord_snoc]
      have hTerm (i : Axis) : X 2 (terms i) := smooth_spatialWord hy _ 2
      obtain ⟨hSum, hCoords, _⟩ := coordinates_sum Finset.univ hTerm
      rw [hSplit, coordinates_sub (smooth_spatialWord hy a 2) hSum, hCoords, map_sub, map_sum]
      have hFirst := ih d (by omega) a z hz
      have hSecond (i : Axis) := ih (d+1+1) (by omega) (Fin.snoc (Fin.snoc a i) i) z hz
      calc
        _ ≤ ‖L (coordinates 2 (spatialWord a y))‖ + ‖∑ i, L (coordinates 2 (terms i))‖ :=
          norm_sub_le _ _
        _ ≤ (4 : ℝ)^n * (C * xNorm 2 z) + ∑ _i : Axis, (4 : ℝ)^n * (C * xNorm 2 z) :=
          add_le_add hFirst (norm_sum_le_of_le _ fun i _ => hSecond i)
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          rw [show Fintype.card Axis = 3 by simp [Axis], Nat.cast_ofNat]
          ring
  intro v hv
  have hBracket : Continuous bracket := (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hOne (k : Space3) : 1 ≤ bracket k :=
    Real.one_le_sqrt.mpr (by linarith only [sq_nonneg ‖k‖])
  have hPos (k : Space3) : 0 < bracket k := zero_lt_one.trans_le (hOne k)
  have hInvNonneg (k : Space3) : 0 ≤ (bracket k)⁻¹ := inv_nonneg.mpr (hPos k).le
  have hInvPow (k : Space3) (n : ℕ) : (bracket k)⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (hInvNonneg k) (inv_le_one_of_one_le₀ (hOne k))
  let s (k : Space3) := (bracket k)⁻¹ ^ (2*N)
  let u := weightedAmp v s
  let f := weightedAmp (toAmp c v) (fun k => (bracket k)⁻¹ ^ (j+1))
  have hf : Amplitude f := (flight_frame_time_negative c j hv).1
  have hu : SmoothEnergy u := by
    intro m
    have he : xWeight m u = weightedAmp (xWeight m v) s := by
      funext k
      simp only [u, xWeight, weightedAmp, smul_smul, mul_comm (bracket k ^ m)]
    rw [X, he]
    exact weighted_amp_of_bound (hv.1 m) (hBracket.measurable.inv.pow_const _) zero_le_one
      (fun k => (abs_of_nonneg (pow_nonneg (hInvNonneg k) _)).le.trans (hInvPow k _))
  have hRestore : xWeight (2*N) u = v := by
    funext k
    simp only [u, xWeight, weightedAmp, smul_smul, s, ← mul_pow, mul_inv_cancel₀ (hPos k).ne',
      one_pow, one_smul]
  let a (k : Space3) := Real.sqrt (c.hbar * ‖k‖) * (bracket k)⁻¹ ^ (j+5)
  have ha : Measurable a :=
    ((measurable_const.mul measurable_norm).sqrt).mul (hBracket.measurable.inv.pow_const _)
  have haBound (k : Space3) : |a k| ≤ Real.sqrt c.hbar := by
    have hRootBracket : Real.sqrt ‖k‖ ≤ bracket k := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨(hPos k).le, ?_⟩
      rw [bracket, Real.sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg (‖k‖ - 1/2)]
    have hRatio : Real.sqrt (c.hbar * ‖k‖) * (bracket k)⁻¹ ≤ Real.sqrt c.hbar := by
      rw [Real.sqrt_mul c.quantum.le, mul_assoc, ← div_eq_mul_inv]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ((div_le_one (hPos k)).2 hRootBracket)
    have hSplit : a k =
        (Real.sqrt (c.hbar * ‖k‖) * (bracket k)⁻¹) * (bracket k)⁻¹ ^ (j+4) := by
      dsimp only [a]
      rw [show j+5 = (j+4)+1 by omega, pow_succ', ← mul_assoc]
    have hRatioNonneg : 0 ≤ Real.sqrt (c.hbar * ‖k‖) * (bracket k)⁻¹ :=
      mul_nonneg (Real.sqrt_nonneg _) (hInvNonneg k)
    rw [hSplit, abs_of_nonneg (mul_nonneg hRatioNonneg (pow_nonneg (hInvNonneg k) _))]
    exact (mul_le_of_le_one_right hRatioNonneg (hInvPow k _)).trans hRatio
  have hWeight : xWeight 2 u =ᵐ[volume] weightedAmp f a := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hRoot : Real.sqrt (c.hbar * ‖k‖) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
    have hCancel : bracket k ^ 2 * s k = (bracket k)⁻¹ ^ (j+1) * (bracket k)⁻¹ ^ (j+5) := by
      have hExp : 2*N = (j+1)+(j+5)+2 := by dsimp only [N]; omega
      dsimp only [s]
      rw [hExp]
      calc
        _ = ((bracket k)⁻¹ ^ (j+1) * (bracket k)⁻¹ ^ (j+5)) *
            (bracket k ^ 2 * (bracket k)⁻¹ ^ 2) := by
          rw [pow_add, pow_add ((bracket k)⁻¹) (j+1) (j+5)]
          ring
        _ = _ := by rw [← mul_pow, mul_inv_cancel₀ (hPos k).ne', one_pow, mul_one]
    simp only [xWeight, u, f, weightedAmp, toAmp, smul_smul, hCancel]
    congr 1
    dsimp only [a]
    field_simp [hRoot]
  have hNorm : xNorm 2 u ≤ Real.sqrt c.hbar * normAmp f :=
    (normAmp_ae_congr hWeight).trans_le (normAmp_weighted_le hf ha (Real.sqrt_nonneg _) haBound)
  have hEst := hPower N 0 (by omega) Fin.elim0 u hu
  rw [spatialWord_zero, hRestore] at hEst
  calc
    _ ≤ (4 : ℝ)^N * (C * xNorm 2 u) := hEst
    _ ≤ (4 : ℝ)^N * (C * (Real.sqrt c.hbar * normAmp f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm hC) (by positivity)
    _ = _ := by dsimp only [f]; ring

end QG.Scalar.Fields
