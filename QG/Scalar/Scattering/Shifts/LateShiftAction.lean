import QG.Scalar.Scattering.Shifts.LateShiftTruncate
import QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

/-! Apply the spatial truncation on the physical date scale. The output
size is fixed before choosing the gain relative to that date. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lateMany_mul_pow lateMany_mul_inv_pow from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

theorem late_shift_action {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) (hf : LateSpatialPrices c B) (N : ℕ) :
    LateManyAction x N (N+1) (hardShiftGatedSkew hB hb) := by
  obtain ⟨C,hC,r,hr⟩ := late_shift_truncate hB hb hf N
  intro F hF
  let R := c.mass * Real.exp (-(((N+1 : ℕ) : ℝ)^2))
  have hR : 0 < R := mul_pos (planck_pos c) (Real.exp_pos _)
  let E := min F (min c.hbar (min B R)) / 4
  have hE : 0 < E := by unfold E; positivity [c.quantum]
  have he : 2*E ≤ min F (min c.hbar (min B R)) := by unfold E at hE ⊢; linarith only [hE]
  obtain ⟨heF,he'⟩ := le_min_iff.mp he
  obtain ⟨heℏ,he''⟩ := le_min_iff.mp he'
  have heR := he''.trans (min_le_right _ _)
  have heB' : 2*E < B := by
    have h := (min_le_right F _).trans ((min_le_right c.hbar _).trans (min_le_left B R))
    unfold E at hE ⊢
    linarith only [hE,h]
  refine ⟨E,hE,?_⟩
  intro p k
  let m := p+(k+1)
  let P := m*r
  refine ⟨p+P+1,?_⟩
  intro b
  let j := b+1+P
  let l := p+j
  refine ⟨l,?_⟩
  intro H hH
  obtain ⟨Q,hQ,hq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hr
  have hpos : 0 < 2*C+1 := by positivity
  filter_upwards [Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT hQ,
    Ioc_mem_nhdsGT (div_pos one_pos hpos)] with s hs hsQ hsC t ht u hu
  have hs₀ := hs.1
  have hsmall : 2*C*s ≤ 1 := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hs₀.le).trans
    ((mul_comm _ _).trans_le ((le_div_iff₀ hpos).mp hsC.2))
  have hCs : C*s ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith : C ≤ 2*C) hs₀.le).trans hsmall
  have hpow {a d : ℕ} (h : a ≤ d) : s^d ≤ s^a := pow_le_pow_of_le_one hs₀.le hs.2 h
  have htime : 1 ≤ |t| * s^l := by
    rw [ht,inv_mul_eq_div]
    exact (one_le_div (pow_pos hs₀ _)).mpr (hpow hH)
  have hD : 1 ≤ (s^p)⁻¹ := one_le_inv₀ (pow_pos hs₀ _) |>.mpr (pow_le_one₀ hs₀.le hs.2)
  have hl : |t| * s^l ≤ |t| * s^j :=
    mul_le_mul_of_nonneg_left (hpow (Nat.le_add_left _ _)) (abs_nonneg _)
  have hP : |t| * s^l ≤ |t| * (s^m)^r := by
    rw [← pow_mul]
    exact hl.trans (mul_le_mul_of_nonneg_left (hpow (Nat.le_add_left _ _)) (abs_nonneg _))
  have hD' : (s^p)⁻¹ ≤ |t| * s^j := by
    rw [inv_le_iff_one_le_mul₀' (pow_pos hs₀ p)]
    rw [mul_left_comm,← pow_add]
    exact htime
  have hδ : s^m ∈ Ioc (0 : ℝ) Q :=
    ⟨pow_pos hs₀ _,(pow_le_of_le_one hs₀.le hs.2 (by unfold m; omega : m ≠ 0)).trans hsQ.2⟩
  have him := hq hδ ϑ (by positivity) (by positivity) hE.le heℏ heB' heR
    (htime.trans hP) (hP.trans (le_mul_of_one_le_left (by positivity) hD)) hu
  refine him.mono heF ?_ ?_ ?_
  · unfold m
    rw [pow_add,mul_assoc C,← mul_assoc (s^p)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ hs₀.ne'),one_mul]
    exact lateMany_mul_pow hs₀.le hCs k
  · rw [← pow_mul,div_eq_mul_inv,mul_assoc,← mul_inv,← pow_add]
    exact lateMany_mul_inv_pow hs₀ hCs _
  · apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ C*(|t| * s^j + |t| * s^j) := mul_le_mul_of_nonneg_left (add_le_add hD' hl) hC
      _ = |t| * (2*C*s^(b+1))*(s^m)^r := by
        unfold j P
        rw [pow_add _ (b+1),pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lateMany_mul_pow hs₀.le hsmall b) (abs_nonneg _))
        (by positivity)

end QG.Scalar.Scattering
