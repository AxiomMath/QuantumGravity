import QG.Canonical.BlackHoles.ClockFit

/-! First derivatives of the actual fitted energy and cancellation of the
energy-window derivative against a common reference value. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Canonical.BH

/-- On a ray in the high-energy partition, the derivative of the actual
fitted-energy error consists of native slope errors and window slopes
weighted by native value errors. Both use one finite window prefix. -/
theorem fittedSchedule_hasDerivAt_sub_common (s : Schedule) (b : Fits) (R : ℝ)
    (y : ℝ → Amp) {e' : ℝ} (he : HasDerivAt (fun t => R * e₀ (y t)) e' 0)
    (hHigh : 2 * r s.floor < R * e₀ (y 0))
    (m : ℝ → ℝ) {m' : ℝ} (hm : HasDerivAt m m' 0)
    (g' : ℕ → ℝ)
    (hg : ∀ j, R * e₀ (y 0) ∈ tsupport (s.χ j) →
      HasDerivAt (fun t => (r j / R) * b.energy j (native R j (y t))) (g' j) 0) :
    let e := R * e₀ (y 0)
    let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
    ∃ N : ℕ,
      (∑ j ∈ Finset.range N, w j e) = 1 ∧
      (∑ j ∈ Finset.range N, deriv (w j) e) = 0 ∧
      HasDerivAt (fun t => fitted s b R (y t) - m t)
        ((∑ j ∈ Finset.range N, w j e * (g' j - m')) +
          e' * ∑ j ∈ Finset.range N, deriv (w j) e *
            ((r j / R) * b.energy j (native R j (y 0)) - m 0)) 0 := by
  let e (t : ℝ) := R * e₀ (y t)
  let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
  let g (j : ℕ) (t : ℝ) := (r j / R) * b.energy j (native R j (y t))
  have hDyad : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hDyad.eventually (eventually_gt_atTop (2 * (e 0 + 1))))
  have hOffPrefix {E : ℝ} (hE : E < e 0 + 1) (j : ℕ) (hj : j ∉ Finset.range N) :
      s.χ j E = 0 := by
    by_contra h
    have hjN := Nat.le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj'))
    have hl := ((s.support j).2.1 (subset_tsupport _ h)).1
    linarith [hN j hjN]
  have hWeight (j : ℕ) (E : ℝ) : HasDerivAt (w j) (deriv (w j) E) E :=
    ((((s.support j).1 1).pow 2).differentiable (by norm_num) E).hasDerivAt
  have hPartition : (fun E => ∑ j ∈ Finset.range N, w j E) =ᶠ[𝓝 (e 0)] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hHigh, gt_mem_nhds (lt_add_one (e 0))] with E hLo hHi
    have hPos : 0 ≤ E := (show 0 ≤ 2 * r s.floor by unfold r; positivity).trans hLo.le
    have hSeries := s.inactive.2.2.2.2 E hPos
    rw [s.inactive.2.2.2.1 E hLo.le, zero_pow (by decide : 2 ≠ 0), sub_zero] at hSeries
    rw [← hSeries.tsum_eq]
    symm
    refine tsum_eq_sum (fun j hj => ?_)
    simp [hOffPrefix hHi j hj]
  have hOne := hPartition.eq_of_nhds
  have hZero : (∑ j ∈ Finset.range N, deriv (w j) (e 0)) = 0 := by
    have hD := HasDerivAt.fun_sum (u := Finset.range N) (fun j _ => hWeight j (e 0))
    exact hD.unique ((hasDerivAt_const (e 0) (1 : ℝ)).congr_of_eventuallyEq hPartition)
  refine ⟨N, hOne, hZero, ?_⟩
  have hBranch (j : ℕ) :
      HasDerivAt (fun t => w j (e t) * g j t)
        (deriv (w j) (e 0) * e' * g j 0 + w j (e 0) * g' j) 0 := by
    by_cases hActive : e 0 ∈ tsupport (s.χ j)
    · have hGate : HasDerivAt (fun t => w j (e t)) (deriv (w j) (e 0) * e') 0 :=
        (hWeight j (e 0)).comp 0 he
      have hRow : HasDerivAt (g j) (g' j) 0 := hg j hActive
      exact hGate.fun_mul hRow
    · have hOpen : IsOpen (tsupport (s.χ j))ᶜ := isClosed_closure.isOpen_compl
      have hOff := he.continuousAt.eventually (hOpen.mem_nhds hActive)
      have hOff' : (fun t => w j (e t) * g j t) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hOff] with t ht
        have h0 : s.χ j (e t) = 0 := by
          by_contra h
          exact ht (subset_tsupport _ h)
        simp [w, h0]
      have hwOff : w j =ᶠ[𝓝 (e 0)] fun _ => 0 := by
        filter_upwards [hOpen.mem_nhds hActive] with E hE
        have h0 : s.χ j E = 0 := by
          by_contra h
          exact hE (subset_tsupport _ h)
        simp [w, h0]
      rw [hwOff.eq_of_nhds, hwOff.deriv_eq]
      simpa only [deriv_const, zero_mul, add_zero] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hOff'
  have hSum := HasDerivAt.fun_sum (u := Finset.range N) (fun j _ => hBranch j)
  have hFit' : (fun t => fitted s b R (y t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j ∈ Finset.range N, w j (e t) * g j t := by
    filter_upwards [he.continuousAt.eventually (gt_mem_nhds (lt_add_one (e 0)))] with t ht
    unfold fitted
    rw [tsum_eq_sum (s := Finset.range N) (fun j hj => by simp [hOffPrefix ht j hj])]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hDer := (hSum.congr_of_eventuallyEq hFit').sub hm
  change HasDerivAt (fun t => fitted s b R (y t) - m t)
    ((∑ j ∈ Finset.range N, w j (e 0) * (g' j - m')) +
      e' * ∑ j ∈ Finset.range N, deriv (w j) (e 0) * (g j 0 - m 0)) 0
  refine hDer.congr_deriv ?_
  calc
    _ = (∑ j ∈ Finset.range N, w j (e 0) * g' j) - m' +
        e' * ∑ j ∈ Finset.range N, deriv (w j) (e 0) * g j 0 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hMove : (∑ j ∈ Finset.range N, deriv (w j) (e 0) * e' * g j 0) =
          ∑ j ∈ Finset.range N, e' * (deriv (w j) (e 0) * g j 0) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hMove]
      ring
    _ = _ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hOne,
        ← Finset.sum_mul, hZero, one_mul, zero_mul, sub_zero]

end QG.Scalar.Geometry
