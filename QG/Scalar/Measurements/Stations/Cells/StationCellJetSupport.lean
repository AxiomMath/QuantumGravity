import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Order.Filter.Finite
import QG.Scalar.Measurements.Stations.Cells.StationCellCarry
import QG.Scalar.Measurements.Stations.Cells.StationCellWave

/-! Support of transverse jets under the lower-order load moment conditions. -/

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

namespace StationCellWave

/-- Vanishing load moments keep the transverse jets supported inside the open cell interval. -/
theorem jet_support (W : StationCellWave) (f : ℝ → ℝ)
    (hf : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3)) {j : ℕ}
    (hM : ∀ i, i < j → ∀ k, k < i + 2 → W.moment f i k = 0) :
    ∀ k, tsupport (W.jet f j k) ⊆ Ioo (-(1/3:ℝ)) (1/3) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      intro k
      by_cases hk : k = 0
      · simpa [W.jet_zero, hk] using hf
      · simp [W.jet_zero, hk]
    | succ j =>
      intro k
      by_cases hk : j + 1 < k
      · simp [W.jet_zero_of_lt f hk]
      have hJet (i : Fin (j + 1)) (l : ℕ) :
          tsupport (W.jet f i.val l) ⊆ Ioo (-(1/3:ℝ)) (1/3) :=
        ih i.val i.isLt (fun m hm l hl => hM m (hm.trans i.isLt) l hl) l
      have hLoad : tsupport (W.load f j k) ⊆ Ioo (-(1/3:ℝ)) (1/3) := by
        intro x hx
        by_contra hx'
        have hZero (l : ℕ) :
            ∀ᶠ y in 𝓝 x, ∀ i : Fin (j + 1), W.jet f i.val l y = 0 := by
          rw [Filter.eventually_all]
          intro i
          exact notMem_tsupport_iff_eventuallyEq.mp (fun hi => hx' (hJet i l hi))
        have hEq : W.load f j k =ᶠ[𝓝 x] 0 := by
          filter_upwards [hZero k, hZero (k - 1)] with y hy hy'
          simp [load, source, stationCellProduct, hy, hy']
        exact (notMem_tsupport_iff_eventuallyEq.mpr hEq) hx
      have hMoment : W.moment f j k = 0 := hM j (Nat.lt_succ_self j) k (by omega)
      have hPrimitive := stationCellPrimitive_support hLoad hMoment
      have hDeriv : tsupport (deriv (W.jet f j k)) ⊆ Ioo (-(1/3:ℝ)) (1/3) :=
        tsupport_deriv_subset.trans (hJet ⟨j, Nat.lt_succ_self j⟩ k)
      have hRate :
          tsupport (fun x => (-(1/2:ℝ)) * W.rate x * deriv (W.jet f j k) x) ⊆
            Ioo (-(1/3:ℝ)) (1/3) :=
        (tsupport_mul_subset_right (f := fun x => (-(1/2:ℝ)) * W.rate x)).trans hDeriv
      have hHalf :
          tsupport (fun x => (1/2:ℝ) * ∫ y in (-(1/2:ℝ))..x, W.load f j k y) ⊆
            Ioo (-(1/3:ℝ)) (1/3) :=
        (tsupport_mul_subset_right (f := fun _ : ℝ => (1/2:ℝ))).trans hPrimitive
      rw [W.jet_succ]
      exact (tsupport_binop_subset (· + ·) (zero_add (0 : ℝ)) _ _).trans (union_subset hRate hHalf)

end StationCellWave

end QG.Scalar.Measurements.Stations
