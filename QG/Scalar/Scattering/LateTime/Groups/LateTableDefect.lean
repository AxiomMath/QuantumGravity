import QG.Scalar.Scattering.LateTime.Groups.LateTableConserving
import QG.Scalar.Scattering.LateTime.Groups.LateSeriesCompare

/-! The column defect of a physical step and its conserving comparison. -/

noncomputable section
open ContinuousLinearMap

namespace QG.Scalar.Scattering.LateTable
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ} (T : LateTable p A ϑ d L B R)

/-- Each retained entry has a nearby column whose jet constants sum to a common price. -/
def ApproxJets (M : ℕ) (u : x.H.E) (ε K : ℝ) : Prop :=
  ∀ z : ↥(lateIndices L), z.val ∈ lateIndices M → ∃ (v : x.H.E) (D : ℝ) (F : ℕ → ℝ),
    ‖u-v‖ ≤ ε ∧
    (∀ j, (T.lift z.val.1 z.val.2.1 z.val.2.2 j).Jets ϑ M v D (F j)) ∧ Summable F ∧
    lateSpinCost (2+z.val.1) (2+z.val.2.1) z.val.2.2 *
      ((∑' j, F j) + (∑' j, (T.lift z.val.1 z.val.2.1 z.val.2.2 j).price) * D) / 4 ≤ K

private theorem jet_defect {M : ℕ} {u : x.H.E} {ε K N t : ℝ}
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hN : 1 ≤ N) (ht : N^3 ≤ |t/c.hbar|)
    (hj : T.ApproxJets M u ε K) (z : ↥(lateIndices L))
    (hx : ‖T.step M t z‖ ≤ 1) (hy : ‖T.conserving M t z‖ ≤ 1) :
    ‖T.step M t z u - T.conserving M t z u‖ ≤ 2*ε + K/N := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  by_cases hm : z.val ∈ lateIndices M
  · obtain ⟨v, D, F, huv, hjet, hf, hprice⟩ := hj z hm
    let X := T.step M t z
    let Y := T.conserving M t z
    have hv : ‖X v - Y v‖ ≤ K/N := by
      have hc := late_series_compare (T.lift z.val.1 z.val.2.1 z.val.2.2)
        ϑ (width d) M (width_bounds d) hN ht v hjet hf
        (T.summable z.val.1 z.val.2.1 z.val.2.2)
        (T.active_series z.val.1 z.val.2.1 z.val.2.2 M).1
        (T.conserving_series z.val.1 z.val.2.1 z.val.2.2 M t).1
      rw [div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc] at hc
      simpa only [X, Y, step, conserving, ite_eq_left hm] using
        hc.trans (div_le_div_of_nonneg_right hprice hN₀.le)
    have hx' : ‖X u - X v‖ ≤ ε := by
      rw [← map_sub]
      exact (X.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hx).trans huv)
    have hy' : ‖Y v - Y u‖ ≤ ε := by
      rw [norm_sub_rev, ← map_sub]
      exact (Y.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hy).trans huv)
    calc
      _ ≤ ‖X u - X v‖ + (‖X v - Y v‖ + ‖Y v - Y u‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (X v) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (Y v) _))
      _ ≤ ε + (K/N + ε) := add_le_add hx' (add_le_add hv hy')
      _ = _ := by ring
  · simp only [step, conserving, ite_eq_right hm, zero_apply, sub_self, norm_zero]
    positivity

/-- The sum of table entries pays one column defect per index in the fixed table. -/
theorem step_defect {M : ℕ} {u : x.H.E} {ε K N t : ℝ}
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hN : 1 ≤ N) (ht : N^3 ≤ |t/c.hbar|)
    (hx : ∀ z, ‖T.step M t z‖ ≤ 1) (hy : ∀ z, ‖T.conserving M t z‖ ≤ 1)
    (hj : T.ApproxJets M u ε K) :
    ‖(∑ z, T.step M t z) u - (∑ z, T.conserving M t z) u‖ ≤
      (Fintype.card ↥(lateIndices L) : ℝ) * (2*ε + K/N) := by
  simp only [sum_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z, ‖T.step M t z u - T.conserving M t z u‖ := norm_sum_le _ _
    _ ≤ ∑ _z : ↥(lateIndices L), (2*ε + K/N) :=
      Finset.sum_le_sum fun z _ => T.jet_defect hε hK hN ht hj z (hx z) (hy z)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Scattering.LateTable
