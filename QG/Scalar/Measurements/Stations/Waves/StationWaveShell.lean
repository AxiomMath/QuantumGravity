import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A shell bound from the low-frequency comparison and the eighteenth moment. -/

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A uniform low-frequency estimate and a high spectral moment control the
entire convergent sum without a constant depending on the finite sublists. -/
theorem stationWaveShell {A B C c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ D > (0:ℝ), ∀ {ι E : Type*} [NormedAddCommGroup E] {N H Q : ℝ},
      1 ≤ N → N ≤ H → 0 ≤ Q → ∀ (θ f : ι → ℝ) (y : ι → E) (z : E), (∀ i, 0 ≤ f i) →
      (Summable f ∧ (∑' i, f i) ≤ C * Q) →
      (Summable (fun i => (θ i)^18 * f i) ∧ (∑' i, (θ i)^18 * f i) ≤ C * N^18 * Q) →
      (∀ S : Finset ι, ‖∑ i ∈ S, y i‖^2 ≤ A * ∑ i ∈ S, f i) →
      (∀ S : Finset ι, (∀ i ∈ S, |θ i| < c*H) →
        ‖∑ i ∈ S, y i‖^2 ≤ B / H^18 * ∑ i ∈ S, f i) →
      HasSum y z → ‖z‖^2 ≤ D * (N/H)^18 * Q := by
  refine ⟨1 + 2*(B*C + A*(C/c^18)), by positivity, ?_⟩
  intro ι E _ N H Q hN hNH hQ θ f y z hf hbase hmoment hgeneral hseparated hy
  classical
  have hH : 0 < H := zero_lt_one.trans_le (hN.trans hNH)
  let R := (N/H)^18 * Q
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hR : R = N^18 * Q / H^18 := by
    rw [show R = (N/H)^18 * Q by rfl, div_pow, div_mul_eq_mul_div]
  have hScaled : Q/H^18 ≤ R := by
    rw [hR]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hQ (one_le_pow₀ hN)) (by positivity)
  have hEven : Even (18 : ℕ) := by decide
  have hmoment₀ (i : ι) : 0 ≤ (θ i)^18 * f i :=
    mul_nonneg (hEven.pow_nonneg _) (hf i)
  have hFinite (S : Finset ι) : ‖∑ i ∈ S, y i‖^2 ≤ (1 + 2*(B*C + A*(C/c^18))) * R := by
    let low := S.filter (fun i => |θ i| < c*H)
    let high := S.filter (fun i => ¬ |θ i| < c*H)
    have hlow : ‖∑ i ∈ low, y i‖^2 ≤ B*C*R := by
      calc
        _ ≤ (B/H^18) * ∑ i ∈ low, f i :=
          hseparated low (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ (B/H^18) * (C*Q) := mul_le_mul_of_nonneg_left
          ((hbase.1.sum_le_tsum low (fun i _ => hf i)).trans hbase.2) (by positivity)
        _ = B*C*(Q/H^18) := by ring
        _ ≤ B*C*R := mul_le_mul_of_nonneg_left hScaled (mul_nonneg hB hC)
    have hhighMoment : (c*H)^18 * (∑ i ∈ high, f i) ≤ C*N^18*Q := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hf i)).trans
        ((hmoment.1.sum_le_tsum high (fun i _ => hmoment₀ i)).trans hmoment.2)
      rw [← hEven.pow_abs (θ i)]
      exact pow_le_pow_left₀ (by positivity) (le_of_not_gt (Finset.mem_filter.mp hi).2) _
    have hhigh : ‖∑ i ∈ high, y i‖^2 ≤ A*(C/c^18)*R := by
      have hfHigh : (∑ i ∈ high, f i) ≤ (C/c^18)*R := by
        calc
          _ ≤ C*N^18*Q/(c*H)^18 := (le_div_iff₀ (by positivity)).2 (by
            simpa only [mul_comm (∑ i ∈ high, f i)] using hhighMoment)
          _ = (C/c^18)*R := by rw [hR, mul_pow, div_mul_eq_div_div]; ring
      refine (hgeneral high).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfHigh hA
    have hsplit : (∑ i ∈ low, y i) + (∑ i ∈ high, y i) = ∑ i ∈ S, y i :=
      Finset.sum_filter_add_sum_filter_not S (fun i => |θ i| < c*H) y
    rw [← hsplit]
    let x := ∑ i ∈ low, y i
    let u := ∑ i ∈ high, y i
    change ‖x+u‖^2 ≤ _
    calc
      ‖x+u‖^2 ≤ (‖x‖ + ‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
      _ ≤ 2*(‖x‖^2 + ‖u‖^2) := by nlinarith only [sq_nonneg (‖x‖ - ‖u‖)]
      _ ≤ 2*(B*C*R + A*(C/c^18)*R) :=
        mul_le_mul_of_nonneg_left (add_le_add hlow hhigh) (by norm_num)
      _ = (2*(B*C + A*(C/c^18)))*R := by ring
      _ ≤ (1 + 2*(B*C + A*(C/c^18)))*R :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hR₀
  have hlimit : Filter.Tendsto (fun S : Finset ι => ‖∑ i ∈ S, y i‖^2)
      Filter.atTop (nhds (‖z‖^2)) := (continuous_norm.pow 2).continuousAt.tendsto.comp hy
  simpa only [R, mul_assoc] using le_of_tendsto' hlimit hFinite

end QG.Scalar.Measurements.Stations
