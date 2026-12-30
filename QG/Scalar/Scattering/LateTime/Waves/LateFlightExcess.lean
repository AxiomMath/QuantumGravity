import QG.Scalar.Scattering.LateTime.Waves.LateColourFlight
import QG.Scalar.Scattering.LateTime.Waves.LateFlightTime
import QG.Scalar.Scattering.Products.OrderedFinite

/-! The part of a finite flight above its leading occupation. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- The occupation components strictly above `n` and at most `N`. -/
def lateFlightExcess {H : Hilbert} (S : Sectors H) (n N : ℕ) (v : H.E) : H.E :=
  ∑ m ∈ Finset.Ioc n N, orderedCount S m v

theorem late_flight_excess_count {H : Hilbert} (S : Sectors H) (n N : ℕ) (v : H.E)
    (m : ℕ) :
    orderedCount S m (lateFlightExcess S n N v) =
      if m ∈ Finset.Ioc n N then orderedCount S m v else 0 := by
  rw [lateFlightExcess, map_sum]
  simp only [orderedCount_count, Finset.sum_ite_eq]

theorem late_flight_excess_mem {H : Hilbert} (S : Sectors H) (n N : ℕ) (v : H.E) :
    lateFlightExcess S n N v ∈ orderedLow S N := by
  intro m hm
  rw [late_flight_excess_count, ite_eq_right (fun h => hm.not_ge (Finset.mem_Ioc.mp h).2)]

/-- Once the count-`n` component and the excess are removed, the
remaining occupations are bounded by the lower-count flight error. -/
theorem late_flight_excess {c : Constants} {x : Realized c} {S : Sectors x.H}
    (hF : x.F = S.fock c.hbar) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a b δ η D : ℝ} {N : ℕ} {v : ℝ → x.H.E},
      n ≤ N → 0 < a → 0 ≤ η → LateColourFlight S n a b δ η v D →
      ∀ t, v t ∈ orderedLow S N → 1 ≤ |t| * η^6 →
        ‖v t - orderedCount S n (v t) - lateFlightExcess S n N (v t)‖ ≤ C*D*η := by
  choose A hA hBound using
    (fun m : Fin n => late_flight_time hF n (m : ℕ) m.isLt.le)
  let C := ∑ m : Fin n, A m
  refine ⟨C, Finset.sum_nonneg (fun m _ => hA m), ?_⟩
  intro a b δ η D N v hn ha hη hFlight t hLow ht
  have hBelow (m : Fin n) : ‖orderedCount S m (v t)‖ ≤ A m*D*η := by
    simpa only [free_norm] using (hBound m (hFlight m) ha hη t t ht ht).2 m.isLt
  have hInterval : Finset.Ico (n+1) (N+1) = Finset.Ioc n N := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hSplit : (∑ m ∈ Finset.range n, orderedCount S m (v t)) +
      orderedCount S n (v t) + lateFlightExcess S n N (v t) = v t := by
    rw [← Finset.sum_range_succ, lateFlightExcess, ← hInterval,
      Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hn), orderedLow_sum S hLow]
  have hResidual : v t - orderedCount S n (v t) - lateFlightExcess S n N (v t) =
      ∑ m ∈ Finset.range n, orderedCount S m (v t) := by
    calc
      _ = (∑ m ∈ Finset.range n, orderedCount S m (v t)) +
          orderedCount S n (v t) + lateFlightExcess S n N (v t) -
          orderedCount S n (v t) - lateFlightExcess S n N (v t) :=
        congrArg (fun w => w - orderedCount S n (v t) - lateFlightExcess S n N (v t)) hSplit.symm
      _ = _ := by abel
  rw [hResidual, ← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ m : Fin n, ‖orderedCount S m (v t)‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin n, A m*D*η := Finset.sum_le_sum fun m _ => hBelow m
    _ = C*D*η := by simp only [C, Finset.sum_mul]

end QG.Scalar.Scattering
