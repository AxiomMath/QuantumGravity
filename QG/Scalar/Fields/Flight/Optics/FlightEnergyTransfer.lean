import QG.Scalar.Fields.Flight.Optics.FlightEnergyCut
import QG.Scalar.Fields.Flight.Screen.TTMomentumCoordinates

/-! Transfer an energy norm estimate to the physical amplitude on the common domain. -/

noncomputable section

namespace QG.Scalar.Fields

open MeasureTheory ScalarModel Boson
open QG.Scalar.Geometry (amplitude_bound_of_truncations amplitudeAdjoint)
open QG.Scalar.Geometry.Dirichlet (pair_re_swap)

open private infraredCut infraredCutAmp toAmp_infraredCutAmp infraredCut_pair
  from QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
open private toAmp_complex_smul from QG.Scalar.Geometry.Flow.AmplitudeAdjoint
open private ratio_le_of_odd_bound from QG.Scalar.Geometry.Flow.AmplitudeTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The sharp physical amplitude bound uses only the common amplitude domain. -/
theorem flight_energy_transfer (c : Constants) {T U : Amp → Amp} {C : ℝ} (hC : 0 < C)
    (hT : ∀ y, Amplitude y → Amplitude (toAmp c y) →
      Amplitude (T y) ∧ Amplitude (toAmp c (T y)) ∧ normAmp (T y) ≤ C * normAmp y)
    (hU : ∀ y, Amplitude y → Amplitude (toAmp c y) →
      Amplitude (U y) ∧ Amplitude (toAmp c (U y)) ∧ normAmp (U y) ≤ C * normAmp y)
    (hs : ∀ v w, Amplitude v → Amplitude (toAmp c v) → Amplitude w → Amplitude (toAmp c w) →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    (v : Amp) (hv : Amplitude v) (hv' : Amplitude (toAmp c v)) :
    normAmp (toAmp c (T v)) ≤ C * normAmp (toAmp c v) := by
  let Domain (y : Amp) : Prop := Amplitude y ∧ Amplitude (toAmp c y)
  have hUnit (a : ℂ) (ha : ‖a‖ = 1) {y : Amp} (hy : Domain y) :
      Domain (a • y) ∧ normAmp (a • y) = normAmp y := by
    have hAmp := amplitude_smul a hy.1
    refine ⟨⟨hAmp, ?_⟩, ?_⟩
    · rw [toAmp_complex_smul]
      exact amplitude_smul a hy.2
    · rw [← ampLp_norm hAmp, ampLp_smul a hy.1, norm_smul, ha, one_mul, ampLp_norm hy.1]
  apply amplitude_bound_of_truncations c (X_zero_iff.mpr (hT v hv hv').1)
  intro N
  rw [← toAmp_infraredCutAmp]
  let P := infraredCutAmp c N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hCut (y : Amp) (hy : Amplitude y) : Domain (P y) ∧
      normAmp (P y) ≤ normAmp y ∧ normAmp (toAmp c (P y)) ≤ (N : ℝ) * normAmp y := by
    obtain ⟨hu,hv,he,hp,_⟩ := flight_energy_cut c N hy
    exact ⟨⟨hu,hv⟩,he,hp⟩
  let A (y : Amp) := P (T y)
  let B := amplitudeAdjoint U P
  have hA (y : Amp) (hy : Domain y) : Domain (A y) ∧ normAmp (A y) ≤ C * normAmp y := by
    obtain ⟨hTy, _, hBound⟩ := hT y hy.1 hy.2
    have hP := hCut (T y) hTy
    exact ⟨hP.1, hP.2.1.trans hBound⟩
  have hB (y : Amp) (hy : Domain y) : Domain (B y) ∧ normAmp (B y) ≤ C * normAmp y := by
    obtain ⟨hIy, hIn⟩ := hUnit Complex.I Complex.norm_I hy
    obtain ⟨hP, hPn, _⟩ := hCut (Complex.I • y) hIy.1
    obtain ⟨hUy, hUy', hUn⟩ := hU (P (Complex.I • y)) hP.1 hP.2
    have hNegI : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
    obtain ⟨hJ, hJn⟩ := hUnit (-Complex.I) hNegI (show Domain _ from ⟨hUy, hUy'⟩)
    refine ⟨hJ, ?_⟩
    change normAmp (-Complex.I • U (P (Complex.I • y))) ≤ _
    rw [hJn, ← hIn]
    exact hUn.trans (mul_le_mul_of_nonneg_left hPn hC.le)
  have hPair (y w : Amp) (hy : Domain y) (hw : Domain w) :
      (pairAmp (toAmp c (A y)) (toAmp c w)).re =
        (pairAmp (toAmp c y) (toAmp c (B w))).re := by
    have hI := (hUnit Complex.I Complex.norm_I hw).1
    have hP := (hCut (Complex.I • w) hI.1).1
    calc
      _ = (pairAmp (toAmp c (A y)) (toAmp c (Complex.I • w))).im := by
        rw [toAmp_complex_smul, pair_smul_right, Complex.I_mul_im]
      _ = (pairAmp (toAmp c (T y)) (toAmp c (P (Complex.I • w)))).im :=
        infraredCut_pair c N (T y) (Complex.I • w)
      _ = (pairAmp (toAmp c y) (toAmp c (U (P (Complex.I • w))))).im :=
        hs y _ hy.1 hy.2 hP.1 hP.2
      _ = _ := by
        rw [show B w = (-Complex.I) • U (P (Complex.I • w)) from rfl, toAmp_complex_smul,
          pair_smul_right, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
  let u : ℕ → Amp := Nat.rec v (fun n y => if n % 2 = 0 then A y else B y)
  have hStep (n : ℕ) : u (n+1) = if n % 2 = 0 then A (u n) else B (u n) := rfl
  have hStepBound (n : ℕ) (hn : Domain (u n)) :
      Domain (u (n+1)) ∧ normAmp (u (n+1)) ≤ C * normAmp (u n) := by
    rw [hStep]
    split
    · exact hA (u n) hn
    · exact hB (u n) hn
  have hu (n : ℕ) : Domain (u n) := by
    induction n with
    | zero => exact ⟨hv, hv'⟩
    | succ n ih => exact (hStepBound n ih).1
  have hEnergy (n : ℕ) : normAmp (u n) ≤ C ^ n * normAmp v := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (hStepBound n (hu n)).2.trans (mul_le_mul_of_nonneg_left ih hC.le)
  let a (n : ℕ) := normAmp (toAmp c (u n))
  have hOdd (n : ℕ) : a (2*n+1) ≤ C ^ (2*n+1) * ((N : ℝ) * normAmp v) := by
    have hEven : (2*n) % 2 = 0 := by omega
    change normAmp (toAmp c (u (2*n+1))) ≤ _
    rw [hStep, ite_eq_left hEven]
    obtain ⟨hTy, _, hNorm⟩ := hT (u (2*n)) (hu (2*n)).1 (hu (2*n)).2
    calc
      _ ≤ (N : ℝ) * normAmp (T (u (2*n))) := (hCut _ hTy).2.2
      _ ≤ (N : ℝ) * (C * normAmp (u (2*n))) := mul_le_mul_of_nonneg_left hNorm hN
      _ ≤ (N : ℝ) * (C * (C ^ (2*n) * normAmp v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEnergy _) hC.le) hN
      _ = _ := by rw [pow_succ]; ring
  have hSelf (n : ℕ) :
      (pairAmp (toAmp c (u (n+1))) (toAmp c (u (n+1)))).re =
        (pairAmp (toAmp c (u (n+2))) (toAmp c (u n))).re := by
    by_cases hEven : n % 2 = 0
    · have hn : u (n+1) = A (u n) := (hStep n).trans (ite_eq_left hEven)
      have hm : u (n+2) = B (u (n+1)) := (hStep (n+1)).trans (ite_eq_right (by omega))
      have h := hPair (u n) (u (n+1)) (hu n) (hu (n+1))
      rw [← hn, ← hm, pair_re_swap (toAmp c (u n)) (toAmp c (u (n+2)))] at h
      exact h
    · have hn : u (n+1) = B (u n) := (hStep n).trans (ite_eq_right hEven)
      have hm : u (n+2) = A (u (n+1)) := (hStep (n+1)).trans (ite_eq_left (by omega))
      have h := (hPair (u (n+1)) (u n) (hu (n+1)) (hu n)).symm
      rwa [← hn, ← hm] at h
  have hLog (n : ℕ) : a (n+1) ^ 2 ≤ a (n+2) * a n := by
    have h := hSelf n
    rw [pair_norm_sq (hu (n+1)).2, ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h.le.trans ((Complex.re_le_norm _).trans (pair_bound (hu (n+2)).2 (hu n).2))
  exact ratio_le_of_odd_bound a (fun _ => Real.sqrt_nonneg _) hLog hC.le
    (mul_nonneg hN (Real.sqrt_nonneg _)) hOdd

end QG.Scalar.Fields
