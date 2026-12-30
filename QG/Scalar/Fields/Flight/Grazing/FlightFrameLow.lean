import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingBand

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

open scoped ComplexConjugate

open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private amplitude_indicator from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalFrequencyFields

set_option maxHeartbeats 1000000 in
theorem flight_frame_low {C r R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    {T : Amp → Amp}
    (hT : ∀ f, X 2 f → X 2 (T f) ∧ xNorm 2 (T f) ≤ C * xNorm 2 f)
    (hs : ∀ v w, X 2 v → X 2 w → (pairAmp (T v) w).re = (pairAmp (T w) v).re)
    {v : Amp} (hv : X 2 v) (hV : ∀ k : Space3, ‖k‖ < R → v k = 0) :
    let u := {k : Space3 | ‖k‖ < r}.indicator (T v)
    Amplitude u ∧ normAmp u ≤ C * ((1+r^2)/R^2) * normAmp v := by
  intro u
  let S : Set Space3 := {k | ‖k‖ < r}
  let H : Set Space3 := {k | R ≤ ‖k‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_norm measurable_const
  have hH : MeasurableSet H := measurableSet_le measurable_const measurable_norm
  have hTv := (hT v hv).1
  have hvA := (amplitude_norm_of_X hv).1
  have huA : Amplitude u := amplitude_indicator hS (amplitude_norm_of_X hTv).1

  have hWeight {a : Amp} (ha : Amplitude a) {w : Space3 → ℝ} {B : ℝ}
      (hm : Measurable w) (hb : ∀ k, |w k| ≤ B) :
      Amplitude (weightedAmp a w) ∧ normAmp (weightedAmp a w) ≤ B * normAmp a := by
    have hX : X 0 a := by simpa only [X, xWeight_zero_eq] using ha
    simpa only [xNorm_zero_eq_normAmp] using
      weighted_amplitude_of_X hX hm (fun k => by simpa only [pow_zero, mul_one] using hb k)
  have hBracket (k : Space3) : bracket k ^ 2 = 1 + ‖k‖^2 := by
    exact Real.sq_sqrt (by positivity)
  let w := S.indicator (fun k => 1 + ‖k‖^2)
  have hw : Measurable w := ((by fun_prop : Measurable (fun k : Space3 => 1 + ‖k‖^2))).indicator hS
  have hwBound (k : Space3) : |w k| ≤ 1 + r^2 := by
    by_cases hk : k ∈ S
    · rw [show w k = 1 + ‖k‖^2 from indicator_of_mem hk _, abs_of_nonneg (by positivity)]
      exact add_le_add le_rfl
        (pow_le_pow_left₀ (norm_nonneg _) (show ‖k‖ < r from hk).le 2)
    · simp only [w, indicator_of_notMem hk, abs_zero]
      positivity
  have huEq : xWeight 2 u = weightedAmp u w := by
    funext k
    change bracket k^2 • S.indicator (T v) k = w k • S.indicator (T v) k
    by_cases hk : k ∈ S
    · rw [hBracket, show w k = 1 + ‖k‖^2 from indicator_of_mem hk _]
    · rw [indicator_of_notMem hk, smul_zero, smul_zero]
  obtain ⟨hu₂, huBound⟩ := hWeight huA hw hwBound
  have huX : X 2 u := by
    change Amplitude (xWeight 2 u)
    rwa [huEq]
  have huNorm : xNorm 2 u ≤ (1 + r^2) * normAmp u := by
    change normAmp (xWeight 2 u) ≤ _
    rwa [huEq]

  let w' := H.indicator (fun k => (1 + ‖k‖^2)⁻¹)
  let v' := weightedAmp v w'
  have hw' : Measurable w' :=
    ((by fun_prop : Measurable (fun k : Space3 => (1 + ‖k‖^2)⁻¹))).indicator hH
  have hw'Bound (k : Space3) : |w' k| ≤ (R^2)⁻¹ := by
    by_cases hk : k ∈ H
    · rw [show w' k = (1 + ‖k‖^2)⁻¹ from indicator_of_mem hk _, abs_of_nonneg (by positivity)]
      apply inv_anti₀ (sq_pos_of_pos hR)
      exact (pow_le_pow_left₀ hR.le (show R ≤ ‖k‖ from hk) 2).trans (le_add_of_nonneg_left zero_le_one)
    · simp only [w', indicator_of_notMem hk, abs_zero]
      positivity
  obtain ⟨hv'A, hv'Norm⟩ := hWeight hvA hw' hw'Bound
  have hvEq (k : Space3) : bracket k^2 • v' k = v k := by
    change bracket k^2 • (w' k • v k) = v k
    by_cases hk : k ∈ H
    · rw [hBracket, show w' k = (1 + ‖k‖^2)⁻¹ from indicator_of_mem hk _,
        smul_smul, mul_inv_cancel₀ (by positivity : (1 + ‖k‖^2 : ℝ) ≠ 0), one_smul]
    · rw [hV k (lt_of_not_ge hk), smul_zero, smul_zero]

  have hTest : pairAmp (T v) u = pairAmp u u := by
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    by_cases hk : k ∈ S
    · have he : u k = T v k := indicator_of_mem hk _
      simp only [he]
    · have he : u k = 0 := indicator_of_notMem hk _
      simp only [he, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hTransfer : pairAmp (T u) v = pairAmp (xWeight 2 (T u)) v' := by
    apply integral_congr_ae
    refine .of_forall fun k => Finset.sum_congr rfl fun a _ => ?_
    have he := congrFun (hvEq k) a
    change ((bracket k ^ 2 : ℝ) : ℂ) * v' k a = v k a at he
    change conj (T u k a) * v k a =
      conj (((bracket k ^ 2 : ℝ) : ℂ) * T u k a) * v' k a
    rw [map_mul, Complex.conj_ofReal, ← he]
    ring

  let B := C * ((1 + r^2)/R^2) * normAmp v
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg hC (div_nonneg (by positivity) (sq_nonneg R))) (Real.sqrt_nonneg _)
  have hSq : normAmp u ^ 2 ≤ B * normAmp u := by
    calc
      _ = (pairAmp u u).re := by rw [pair_norm_sq huA, ← Complex.ofReal_pow, Complex.ofReal_re]
      _ = (pairAmp (T u) v).re := by rw [← hTest, hs v u hv huX]
      _ = (pairAmp (xWeight 2 (T u)) v').re := by rw [hTransfer]
      _ ≤ xNorm 2 (T u) * normAmp v' :=
        (Complex.re_le_norm _).trans (pair_bound (hT u huX).1 hv'A)
      _ ≤ (C * ((1 + r^2) * normAmp u)) * ((R^2)⁻¹ * normAmp v) :=
        mul_le_mul ((hT u huX).2.trans (mul_le_mul_of_nonneg_left huNorm hC)) hv'Norm
          (Real.sqrt_nonneg _) (mul_nonneg hC (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
      _ = _ := by dsimp only [B]; ring
  refine ⟨huA, ?_⟩
  change normAmp u ≤ B
  by_contra! h
  exact (mul_lt_mul_of_pos_right h (hB.trans_lt h)).not_ge (by simpa only [pow_two] using hSq)

end QG.Scalar.Fields
