import QG.Scalar.Measurements.Stations.Cells.StationCellFurther
import QG.Scalar.Measurements.Stations.Cells.StationCellForce

/-! Extend the two polar traces by integrating their coupled recurrence. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationColumnForce_regular {C F : ℕ → ℝ → ℝ} {e : ℝ} {n : ℕ}
    (he : 0 < e) (hC : ∀ k, ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ (C k) x)
    (hF : ∀ k ≤ n, ContDiff ℝ ∞ (F k))
    (hz : ∀ k ≤ n, ∀ x : ℝ, x < e → F k x = 0) :
    ContDiff ℝ ∞ (stationCellForce C F n) ∧ ∀ x : ℝ, x < e → stationCellForce C F n x = 0 := by
  have hZero (x : ℝ) (hx : x < e) : stationCellForce C F n x = 0 := by
    unfold stationCellForce
    exact Finset.sum_eq_zero fun m _ => by
      rw [hz m.val (Nat.le_of_lt_succ m.isLt) x hx, mul_zero, mul_zero]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hZero⟩
  by_cases hx : 0 < x
  · unfold stationCellForce
    apply ContDiffAt.sum
    intro m _
    exact contDiffAt_const.mul ((hC (n-m.val) x hx).mul
      (hF m.val (Nat.le_of_lt_succ m.isLt)).contDiffAt)
  · have hNear := (gt_mem_nhds ((not_lt.mp hx).trans_lt he)).mono fun y hy => hZero y hy
    exact contDiffAt_const.congr_of_eventuallyEq hNear

/-- Integrate each new transverse jet from the common radial tip. -/
theorem stationColumnFurther
    {G : Fin 2 → ℝ → ℝ} {A V : Fin 2 → Fin 2 → ℕ → ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (hA : ∀ i j k, ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ (A i j k) x)
    (hV : ∀ i j k, ∀ x : ℝ, 0 < x → ContDiffAt ℝ ∞ (V i j k) x)
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hs : ∀ i, ∀ x : ℝ, x < e → G i x = 0) (d : ℕ) :
    ∃ H : Fin 2 → ℕ → ℝ → ℝ, (∀ i, H i 0 = G i) ∧
      (∀ i, ∀ k ≤ d, ContDiff ℝ ∞ (H i k)) ∧
      (∀ i, ∀ k ≤ d, ∀ x : ℝ, x < e → H i k x = 0) ∧
      ∀ i, ∀ k < d, ∀ x, 2 * deriv (H i (k+1)) x + deriv (deriv (H i k)) x =
        ∑ j, (2 * stationCellForce (A i j) (fun m => deriv (H j m)) k x +
          stationCellForce (V i j) (H j) k x) := by
  induction d with
  | zero =>
    exact ⟨fun i _ => G i, fun _ => rfl, fun i _ _ => hG i, fun i _ _ => hs i,
      fun _ k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ n ih =>
    obtain ⟨H, hTrace, hSmooth, hZero, hEq⟩ := ih
    have derivativeZero {F : ℝ → ℝ} (hF : ∀ x : ℝ, x < e → F x = 0)
        (x : ℝ) (hx : x < e) : deriv F x = 0 := by
      have hNear : F =ᶠ[𝓝 x] fun _ => 0 := (gt_mem_nhds hx).mono fun y hy => hF y hy
      exact hNear.deriv_eq.trans (deriv_const x 0)
    have hFirstSmooth (i : Fin 2) (k : ℕ) (hk : k ≤ n) : ContDiff ℝ ∞ (deriv (H i k)) :=
      (contDiff_infty_iff_deriv.mp (hSmooth i k hk)).2
    have hFirstZero (i : Fin 2) (k : ℕ) (hk : k ≤ n) (x : ℝ) (hx : x < e) :
        deriv (H i k) x = 0 := derivativeZero (hZero i k hk) x hx
    have hAForce (i j : Fin 2) :=
      stationColumnForce_regular (n := n) he (hA i j) (hFirstSmooth j) (hFirstZero j)
    have hVForce (i j : Fin 2) :=
      stationColumnForce_regular (n := n) he (hV i j) (hSmooth j) (hZero j)
    let load (i : Fin 2) (x : ℝ) := ∑ j,
      (2 * stationCellForce (A i j) (fun m => deriv (H j m)) n x +
        stationCellForce (V i j) (H j) n x)
    have hLoadSmooth (i : Fin 2) : ContDiff ℝ ∞ (load i) := by
      unfold load
      apply ContDiff.sum
      intro j _
      exact ((contDiff_const (c := (2 : ℝ))).mul (hAForce i j).1).add (hVForce i j).1
    have hLoadZero (i : Fin 2) (x : ℝ) (hx : x < e) : load i x = 0 := by
      unfold load
      exact Finset.sum_eq_zero fun j _ => by
        rw [(hAForce i j).2 x hx, (hVForce i j).2 x hx, mul_zero, add_zero]
    let rhs (i : Fin 2) (x : ℝ) := (load i x - deriv (deriv (H i n)) x) / 2
    have hRhsSmooth (i : Fin 2) : ContDiff ℝ ∞ (rhs i) :=
      ((hLoadSmooth i).sub (contDiff_infty_iff_deriv.mp (hFirstSmooth i n le_rfl)).2).div_const 2
    have hRhsZero (i : Fin 2) (x : ℝ) (hx : x < e) : rhs i x = 0 := by
      simp only [rhs, hLoadZero i x hx, derivativeZero (hFirstZero i n le_rfl) x hx,
        sub_self, zero_div]
    let next (i : Fin 2) (x : ℝ) := ∫ y in (0:ℝ)..x, rhs i y
    have hNextDeriv (i : Fin 2) (x : ℝ) : HasDerivAt (next i) (rhs i x) x := by
      have hc := (hRhsSmooth i).continuous
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hNextSmooth (i : Fin 2) : ContDiff ℝ ∞ (next i) :=
      contDiff_infty_iff_deriv.mpr ⟨fun x => (hNextDeriv i x).differentiableAt,
        (funext fun x => (hNextDeriv i x).deriv).symm ▸ hRhsSmooth i⟩
    have hNextZero (i : Fin 2) (x : ℝ) (hx : x < e) : next i x = 0 := by
      calc
        next i x = ∫ y in (0:ℝ)..x, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rcases mem_uIcc.mp hy with h | h
          · exact hRhsZero i y (h.2.trans_lt hx)
          · exact hRhsZero i y (h.2.trans_lt he)
        _ = 0 := by simp
    let H' (i : Fin 2) := Function.update (H i) (n+1) (next i)
    have hOld (i : Fin 2) (k : ℕ) (hk : k ≤ n) : H' i k = H i k :=
      Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hk)) _ _
    have hNew (i : Fin 2) : H' i (n+1) = next i := Function.update_self _ _ _
    have hForce (C : ℕ → ℝ → ℝ) (read : (ℝ → ℝ) → ℝ → ℝ) (j : Fin 2)
        (k : ℕ) (hk : k ≤ n) (x : ℝ) :
        stationCellForce C (fun m => read (H' j m)) k x =
          stationCellForce C (fun m => read (H j m)) k x := by
      unfold stationCellForce
      exact Finset.sum_congr rfl fun m _ => by
        simp only [hOld j m.val ((Nat.le_of_lt_succ m.isLt).trans hk)]
    have hLoads (i : Fin 2) (k : ℕ) (hk : k ≤ n) (x : ℝ) :
        (∑ j, (2 * stationCellForce (A i j) (fun m => deriv (H' j m)) k x +
          stationCellForce (V i j) (H' j) k x)) =
        ∑ j, (2 * stationCellForce (A i j) (fun m => deriv (H j m)) k x +
          stationCellForce (V i j) (H j) k x) := by
      apply Finset.sum_congr rfl
      intro j _
      have hValue : stationCellForce (V i j) (H' j) k x = stationCellForce (V i j) (H j) k x :=
        hForce (V i j) id j k hk x
      rw [hForce (A i j) deriv j k hk x, hValue]
    refine ⟨H', fun i => (hOld i 0 (Nat.zero_le n)).trans (hTrace i), ?_, ?_, ?_⟩
    · intro i k hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · rw [hOld i k (Nat.le_of_lt_succ hk)]
        exact hSmooth i k (Nat.le_of_lt_succ hk)
      · rw [hNew]
        exact hNextSmooth i
    · intro i k hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · rw [hOld i k (Nat.le_of_lt_succ hk)]
        exact hZero i k (Nat.le_of_lt_succ hk)
      · rw [hNew]
        exact hNextZero i
    · intro i k hk x
      rw [hLoads i k (Nat.le_of_lt_succ hk) x]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | hk
      · rw [hOld i (k+1) (Nat.succ_le_of_lt hk), hOld i k hk.le]
        exact hEq i k hk x
      · subst k
        rw [hNew, hOld i n le_rfl, (hNextDeriv i x).deriv]
        change 2 * ((load i x - deriv (deriv (H i n)) x) / 2) +
          deriv (deriv (H i n)) x = load i x
        ring

end QG.Scalar.Measurements.Stations
