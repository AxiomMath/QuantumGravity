import QG.Scalar.Scattering.PhaseSpace.PairTripleConservation
import QG.Scalar.Scattering.Collision.Generators.Support
import QG.Scalar.Scattering.SoftLimits.Packets.SoftUniformHilbertSchmidt

/-! The original marked coefficient is supported on the regular hard-pair fibre. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem timelike_of_massShell {r : ℕ} {p : Shell r} (hp : massShell p) :
    ‖(total p).2‖ < (total p).1 := by
  have hm := Real.sqrt_pos.mp hp.2
  rw [minkowski, real_inner_self_eq_norm_sq] at hm
  have hE : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  nlinarith [norm_nonneg (total p).2]

private theorem minkowski_sub_null (P : Four) (k : Space3) :
    minkowski (P - nullVec k) (P - nullVec k) =
      minkowski P P - 2 * minkowski P (nullVec k) := by
  simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm k P.2]
  ring

/-- Any nonzero entry of the original reference mark lies on the hard-pair
chart and in the soft-window range, on the conserving mass shell. -/
theorem pairTripleBranch_of_originalMark_ne_zero (A : CollisionData) (c : Constants)
    {p : Shell 2} {q : Shell 3} (hp : massShell p) (hq : massShell q)
    (hPq : total p = total q) {i j : Axis} (h : originalMark A c p q 2 i j ≠ 0) :
    (p, q) ∈ pairTripleBranch ∧ invariantMass (total p) / c.mass ∈ Ioo (0 : ℝ) (1/2) := by
  let P := total p
  let m := invariantMass P
  let t := m / c.mass
  let ρ := -minkowski P (nullVec (q 2)) / m^2
  have hm : 0 < m := hp.2
  have ht : 0 < t := div_pos hm (planck_pos c)
  have hwin : originalWindow A c p q 2 ≠ 0 := fun hz => h (originalMark_zero A c p q 2 i j hz)
  have ht' : t < 1/2 := by
    by_contra! hle
    apply hwin
    unfold originalWindow
    dsimp only
    rw [show A.ceiling (invariantMass P / c.mass) = 0 from A.windows.2.2.1 t hle]
    simp only [zero_mul]
  have hratio : A.ratio t ρ ≠ 0 := by
    intro hz
    apply hwin
    unfold originalWindow
    dsimp only
    rw [show A.ratio (invariantMass P / c.mass) (-minkowski P (nullVec (q 2)) /
        (invariantMass P)^2) = 0 from hz, mul_zero]
  have hρ : ρ ≤ t^4 := ((A.windows.2.2.2 t ⟨ht, ht'⟩).1 (subset_tsupport _ hratio)).2
  have hpow : t^4 < 1/2 :=
    (pow_le_pow_of_le_one ht.le (ht'.le.trans (by norm_num)) (by decide : 1 ≤ 4)).trans_lt
      (by simpa only [pow_one] using ht')
  have hρ' : -minkowski P (nullVec (q 2)) < m^2 * (1/2) := by
    have hle := (div_lt_iff₀ (sq_pos_of_pos hm)).mp (hρ.trans_lt hpow)
    change -minkowski P (nullVec (q 2)) < 1/2 * m^2 at hle
    rwa [mul_comm] at hle
  have hm₂ : m^2 = -minkowski P P := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  have hQ : P - nullVec (q 2) = nullVec (q 0) + nullVec (q 1) := by
    rw [show P = total q from hPq, total, Fin.sum_univ_three, add_sub_cancel_right]
  have hs : minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) < 0 := by
    rw [minkowski_sub_null]
    nlinarith only [hm₂, hρ']
  have hE : 0 ≤ (P - nullVec (q 2)).1 := by
    rw [hQ]
    simp only [Prod.fst_add, nullVec]
    positivity
  have hN : ‖(P - nullVec (q 2)).2‖ < (P - nullVec (q 2)).1 := by
    rw [minkowski, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (P - nullVec (q 2)).2]
  have hhard : q ∈ tripleHardTimelike := by
    change ‖(total (fun r : Fin 2 => q (r.castAdd 1))).2‖ <
      (total (fun r : Fin 2 => q (r.castAdd 1))).1
    rw [total, Fin.sum_univ_two]
    rwa [hQ] at hN
  exact ⟨⟨timelike_of_massShell hp, hhard, hq.1 2⟩, ht, ht'⟩

/-- The complete conserving measure sees the original mark only on its
regular marked chart. -/
theorem ae_originalMark_eq_zero_off_pairTripleBranch (A : CollisionData) (c : Constants)
    (i j : Axis) :
    ∀ᵐ z ∂conservingMeasure 2 3,
      z ∉ pairTripleBranch → originalMark A c z.1 z.2 2 i j = 0 := by
  filter_upwards [(conservingMeasure_spec 2 3).1] with z hz hout
  by_contra h
  exact hout (pairTripleBranch_of_originalMark_ne_zero A c hz.1 hz.2.1 hz.2.2 h).1

end QG.Scalar.Scattering
