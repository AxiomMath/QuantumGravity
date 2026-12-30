import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QG.Scalar.Measurements.Stations.Cells.StationCellForce

/-! Extension of a finite list of transverse station jets from the radial tip. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Integrate the differential recurrence from the tip to extend the jet list. -/
theorem stationCellFurther {V F : ℕ → ℝ → ℝ} {d : ℕ} {l : ℝ}
    (hl : 0 < l) (hv : ∀ j, ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ (V j) x)
    (hf : ∀ j ≤ d, ContDiff ℝ ∞ (F j))
    (hs : ∀ j ≤ d, ∀ x : ℝ, x < l → F j x = 0)
    (he : ∀ j < d, ∀ x, 2 * deriv (F (j+1)) x + deriv (deriv (F j)) x =
      stationCellForce V F j x)
    (k : ℕ) (hk : d ≤ k) :
    ∃ H : ℕ → ℝ → ℝ, (∀ j ≤ d, H j = F j) ∧
      (∀ j ≤ k, ContDiff ℝ ∞ (H j)) ∧
      (∀ j ≤ k, ∀ x : ℝ, x < l → H j x = 0) ∧
      ∀ j < k, ∀ x, 2 * deriv (H (j+1)) x + deriv (deriv (H j)) x =
        stationCellForce V H j x := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨F, fun _ _ => rfl, hf, hs, he⟩
  | succ n hn ih =>
    obtain ⟨H, hKeep, hSmooth, hZero, hEq⟩ := ih
    let load := stationCellForce V H n
    have hLoadZero (x : ℝ) (hx : x < l) : load x = 0 := by
      change (∑ i : Fin (n+1), (n.choose i.val : ℝ) * (V (n-i.val) x * H i.val x)) = 0
      exact Finset.sum_eq_zero fun i _ => by
        rw [hZero i.val (Nat.le_of_lt_succ i.isLt) x hx, mul_zero, mul_zero]
    have hLoadSmooth : ContDiff ℝ ∞ load := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : 0 < x
      · change ContDiffAt ℝ ∞
          (fun y => ∑ i : Fin (n+1), (n.choose i.val : ℝ) * (V (n-i.val) y * H i.val y)) x
        apply ContDiffAt.sum
        intro i _
        exact contDiffAt_const.mul ((hv _ x hx).mul
          (hSmooth i.val (Nat.le_of_lt_succ i.isLt)).contDiffAt)
      · have hNear := (gt_mem_nhds ((not_lt.mp hx).trans_lt hl)).mono fun y hy => hLoadZero y hy
        exact contDiffAt_const.congr_of_eventuallyEq hNear
    let rhs (x : ℝ) := (load x - deriv (deriv (H n)) x) / 2
    have hSecondSmooth : ContDiff ℝ ∞ (deriv (deriv (H n))) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (hSmooth n le_rfl)).2).2
    have hRhsSmooth : ContDiff ℝ ∞ rhs := (hLoadSmooth.sub hSecondSmooth).div_const 2
    have hRhsZero (x : ℝ) (hx : x < l) : rhs x = 0 := by
      have hNear : H n =ᶠ[𝓝 x] fun _ => 0 :=
        (gt_mem_nhds hx).mono fun y hy => hZero n le_rfl y hy
      have hFirst : deriv (H n) =ᶠ[𝓝 x] fun _ => 0 :=
        hNear.deriv.mono fun y hy => hy.trans (deriv_const y 0)
      have hSecond := hFirst.deriv_eq.trans (deriv_const x 0)
      simp only [rhs, hLoadZero x hx, hSecond, sub_self, zero_div]
    let next (x : ℝ) := ∫ y in (0:ℝ)..x, rhs y
    have hNextDeriv (x : ℝ) : HasDerivAt next (rhs x) x :=
      intervalIntegral.integral_hasDerivAt_right (hRhsSmooth.continuous.intervalIntegrable 0 x)
        hRhsSmooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
        hRhsSmooth.continuous.continuousAt
    have hNextSmooth : ContDiff ℝ ∞ next := by
      apply contDiff_infty_iff_deriv.mpr
      exact ⟨fun x => (hNextDeriv x).differentiableAt,
        (funext fun x => (hNextDeriv x).deriv).symm ▸ hRhsSmooth⟩
    have hNextZero (x : ℝ) (hx : x < l) : next x = 0 := by
      calc
        next x = ∫ y in (0:ℝ)..x, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rcases mem_uIcc.mp hy with hy | hy
          · exact hRhsZero y (hy.2.trans_lt hx)
          · exact hRhsZero y (hy.2.trans_lt hl)
        _ = 0 := by simp
    let H' := Function.update H (n+1) next
    have hOld (j : ℕ) (hj : j ≤ n) : H' j = H j :=
      Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hj)) _ _
    have hNew : H' (n+1) = next := Function.update_self _ _ _
    have hForce (j : ℕ) (hj : j ≤ n) (x : ℝ) :
        stationCellForce V H' j x = stationCellForce V H j x := by
      unfold stationCellForce
      exact Finset.sum_congr rfl fun i _ => by
        rw [hOld i.val ((Nat.le_of_lt_succ i.isLt).trans hj)]
    refine ⟨H', fun j hj => (hOld j (hj.trans hn)).trans (hKeep j hj), ?_, ?_, ?_⟩
    · intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · rw [hOld j (Nat.le_of_lt_succ hj)]
        exact hSmooth j (Nat.le_of_lt_succ hj)
      · rw [hNew]
        exact hNextSmooth
    · intro j hj x hx
      rcases lt_or_eq_of_le hj with hj | rfl
      · rw [hOld j (Nat.le_of_lt_succ hj)]
        exact hZero j (Nat.le_of_lt_succ hj) x hx
      · rw [hNew]
        exact hNextZero x hx
    · intro j hj x
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
      · rw [hOld (j+1) (Nat.succ_le_of_lt hj), hOld j hj.le, hForce j hj.le]
        exact hEq j hj x
      · subst j
        rw [hNew, hOld n le_rfl, hForce n le_rfl, (hNextDeriv x).deriv]
        change 2 * ((load x - deriv (deriv (H n)) x) / 2) + deriv (deriv (H n)) x = load x
        ring

end QG.Scalar.Measurements.Stations
