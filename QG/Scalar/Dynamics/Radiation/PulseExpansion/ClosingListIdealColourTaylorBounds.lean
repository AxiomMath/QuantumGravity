import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorPath
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Centre and velocity remainder estimates for the finite Taylor polynomial. -/

noncomputable section

open MeasureTheory Filter Set Finset.HasAntidiagonal
open scoped BigOperators

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private idealColourTaylorLabels idealColourTaylorLp idealColourTaylorPolar
  idealColourTaylorPolar_norm idealColourTaylor_bilinear_sum from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorAlgebra
open private idealColourTaylorCentre idealColourTaylorDerivative idealColourTaylor_map_centre
  idealColourTaylor_map_derivative from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTaylorPath

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert}

private theorem idealColourTaylor_tail_norm
    (f : ℕ → idealColourTaylorLabels) {m : ℕ} {D q s : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hs : |s| ≤ 1)
    (hF : ∀ i ≤ m, normAmp (f i) ≤ D*q^i) {l k : ℕ} (hRange : l+k ≤ m+1) :
    ‖∑ j ∈ Finset.range l, s^(j+k) • idealColourTaylorLp (f (j+k))‖ ≤ (l : ℝ)*D*q^k := by
  have hTerm (j : ℕ) (hj : j ∈ Finset.range l) :
      ‖s^(j+k) • idealColourTaylorLp (f (j+k))‖ ≤ D*q^k := by
    have hIndex : j+k ≤ m := by have := Finset.mem_range.mp hj; omega
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have hCoeff : ‖idealColourTaylorLp (f (j+k))‖ ≤ D*q^(j+k) :=
      (ampLp_norm (f (j+k)).property).trans_le (hF _ hIndex)
    calc
      _ ≤ 1*(D*q^(j+k)) := mul_le_mul (pow_le_one₀ (abs_nonneg s) hs) hCoeff
        (norm_nonneg _) zero_le_one
      _ ≤ D*q^k := by
        rw [one_mul, pow_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (pow_nonneg hq k) (pow_le_one₀ hq hq₁)) hD
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans_eq ?_)
  simp [mul_assoc]

private theorem idealColourTaylor_centre_remainders
    (f : ℕ → idealColourTaylorLabels) {m : ℕ} (hm : 1 ≤ m) {D q s : ℝ}
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hs : |s| ≤ 1)
    (hF : ∀ i ≤ m, normAmp (f i) ≤ D*q^i) :
    ‖idealColourTaylorLp (idealColourTaylorCentre f m s) - idealColourTaylorLp (f 0)‖ ≤ (m : ℝ)*D*q ∧
      ‖idealColourTaylorLp (idealColourTaylorCentre f m s) - idealColourTaylorLp (f 0) -
        s • idealColourTaylorLp (f 1)‖ ≤ (m : ℝ)*D*q^2 := by
  have hTail : idealColourTaylorLp (idealColourTaylorCentre f m s) - idealColourTaylorLp (f 0) =
      ∑ j ∈ Finset.range m, s^(j+1) • idealColourTaylorLp (f (j+1)) := by
    rw [idealColourTaylor_map_centre, Finset.sum_range_succ']
    simp
  refine ⟨?_, ?_⟩
  · rw [hTail]
    simpa only [pow_one] using idealColourTaylor_tail_norm f hD hq hq₁ hs hF (l := m) (k := 1) le_rfl
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [hTail, Finset.sum_range_succ']
    simp only [zero_add, pow_one, add_sub_cancel_right]
    exact (idealColourTaylor_tail_norm f hD hq hq₁ hs hF (l := l) (k := 2) (by omega)).trans
      (by gcongr; exact_mod_cast Nat.le_succ l)

private theorem idealColourTaylor_velocity_remainder
    (S : Sectors H) (c : Constants) (A : Op H) (f : ℕ → idealColourTaylorLabels)
    {m : ℕ} {K D s : ℝ} (hA : (3/c.hbar)*‖A‖ ≤ K) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hKD : K*D ≤ 1) (hs : |s| ≤ 1)
    (hF : ∀ i ≤ m, normAmp (f i) ≤ D*(K*D)^i)
    (hRec : ∀ j < m, ((j : ℝ)+1) • idealColourTaylorLp (f (j+1)) =
      ∑ i ∈ Finset.range (j+1), idealColourTaylorPolar S c A (f i) (f (j-i))) :
    ‖idealColourTaylorPolar S c A (idealColourTaylorCentre f m s) (idealColourTaylorCentre f m s) -
      idealColourTaylorLp (idealColourTaylorDerivative f m s)‖ ≤
      ((m : ℝ)+1)^2*(K*D^2*(K*D)^m) := by
  let B := idealColourTaylorPolar S c A
  let q := K*D
  let J := Finset.range (m+1) ×ˢ Finset.range (m+1)
  let degree (p : ℕ × ℕ) := p.1+p.2
  let term (p : ℕ × ℕ) := s^(degree p) • B (f p.1) (f p.2)
  let lo := J.filter (fun p => degree p < m)
  let hi := J.filter (fun p => ¬ degree p < m)
  have hQuadratic : B (idealColourTaylorCentre f m s) (idealColourTaylorCentre f m s) =
      ∑ p ∈ J, term p := idealColourTaylor_bilinear_sum B f (m+1) s
  have hLinear : idealColourTaylorLp (idealColourTaylorDerivative f m s) = ∑ p ∈ lo, term p := by
    have hMaps (p : ℕ × ℕ) (hp : p ∈ lo) : degree p ∈ Finset.range m :=
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    rw [idealColourTaylor_map_derivative, ← Finset.sum_fiberwise_of_maps_to hMaps term]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hFiber : lo.filter (fun p => degree p = j) = antidiagonal j := by
      ext p
      simp only [lo, J, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.HasAntidiagonal.mem_antidiagonal, degree]
      omega
    rw [hFiber, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm, ← smul_smul, hRec j hjm,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hIndex : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [term, degree, Nat.add_sub_of_le hIndex, B]
  have hSplit : (∑ p ∈ lo, term p) + ∑ p ∈ hi, term p = ∑ p ∈ J, term p :=
    Finset.sum_filter_add_sum_filter_not J (fun p => degree p < m) term
  have hTerm (p : ℕ × ℕ) (hp : p ∈ hi) : ‖term p‖ ≤ K*D^2*q^m := by
    have hpJ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpJ.1)
    have hp₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpJ.2)
    have hDegree : m ≤ p.1+p.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hq₀ : 0 ≤ q := mul_nonneg hK hD
    have hq₁ : q ≤ 1 := hKD
    have hNorm : ‖B (f p.1) (f p.2)‖ ≤ K*D^2*q^(p.1+p.2) := by
      calc
        _ ≤ K * normAmp (f p.1) * normAmp (f p.2) := idealColourTaylorPolar_norm S c A hA _ _
        _ ≤ K*(D*q^p.1)*(D*q^p.2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hF _ hp₁) hK) (hF _ hp₂)
            (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; ring
    dsimp only [term]
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    calc
      _ ≤ 1*(K*D^2*q^(p.1+p.2)) := mul_le_mul (pow_le_one₀ (abs_nonneg s) hs) hNorm
        (norm_nonneg _) zero_le_one
      _ ≤ K*D^2*q^m := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀ hq₁ hDegree) (by positivity)
  have hCard : (hi.card : ℝ) ≤ ((m : ℝ)+1)^2 := by
    have h : hi.card ≤ (m+1)^2 :=
      (Finset.card_filter_le J _).trans_eq (by simp [J, pow_two])
    exact_mod_cast h
  change ‖B _ _ - _‖ ≤ _
  rw [hQuadratic, hLinear, ← hSplit, add_sub_cancel_left]
  calc
    _ ≤ ∑ p ∈ hi, ‖term p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ hi, K*D^2*q^m := Finset.sum_le_sum hTerm
    _ = (hi.card : ℝ)*(K*D^2*q^m) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)

end QG.Scalar.Dynamics.Radiation
