import QG.Scalar.Measurements.Stations.Cells.StationColumnFurther
import QG.Scalar.Measurements.Stations.Cells.StationCellWaveLift
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Two-component Taylor lift at the fixed characteristic coordinate. -/

noncomputable section

open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Lift the prescribed traces to Taylor polynomials whose jets satisfy the coupled recurrence. -/
theorem stationColumnLift {b e : ℝ} (he : 0 < e)
    {A V : Fin 2 → Fin 2 → ℝ × ℝ → ℝ} {G : Fin 2 → ℝ → ℝ}
    (hA : ∀ i j, ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (A i j) p)
    (hV : ∀ i j, ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ (V i j) p)
    (hg : ∀ i, ContDiff ℝ ∞ (G i)) (hs : ∀ i, ∀ x : ℝ, x < e → G i x = 0) (d : ℕ) :
    ∃ (w : Fin 2 → ℝ × ℝ → ℝ) (F : Fin 2 → ℕ → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (w i)) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 < e → w i p = 0) ∧
      (∀ i, ∀ x, w i (b,x) = G i x) ∧
      (∀ i, ∀ k ≤ d, ∀ x, iteratedDeriv k (fun t => w i (t,x)) b = F i k x) ∧
      ∀ i, ∀ k < d, ∀ x, 2 * deriv (F i (k+1)) x + deriv (deriv (F i k)) x =
        ∑ j, (2 * stationCellForce (fun m y => iteratedDeriv m (fun t => A i j (t,y)) b)
                    (fun m => deriv (F j m)) k x +
              stationCellForce (fun m y => iteratedDeriv m (fun t => V i j (t,y)) b)
                    (F j) k x) := by
  have hJet {C : ℝ × ℝ → ℝ}
      (hC : ∀ p : ℝ × ℝ, 0 < p.2 → ContDiffAt ℝ ∞ C p) (k : ℕ) (x : ℝ) (hx : 0 < x) :
      ContDiffAt ℝ ∞ (fun y => iteratedDeriv k (fun t => C (t,y)) b) x := by
    refine contDiffAt_infty.mpr fun n => ?_
    have hTime := stationWaveTime_regular (p := (b,x)) k n ((hC (b,x) hx).of_le (by simp))
    exact hTime.comp x (f := fun y => (b,y)) (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨F, hInitial, hSmooth, hZero, hRecurrence⟩ :=
    stationColumnFurther
      (A := fun i j k y => iteratedDeriv k (fun t => A i j (t,y)) b)
      (V := fun i j k y => iteratedDeriv k (fun t => V i j (t,y)) b)
      he (fun i j => hJet (hA i j)) (fun i j => hJet (hV i j)) hg hs d
  have hPolynomial (i : Fin 2) := stationCellTaylorPolynomial b d (F i) (hSmooth i)
  choose w hw hOff hTrace using hPolynomial
  refine ⟨w, F, hw, fun i p hp => hOff i p (fun k hk => hZero i k hk p.2 hp), ?_, hTrace, hRecurrence⟩
  intro i x
  simpa only [iteratedDeriv_zero, hInitial i] using hTrace i 0 (Nat.zero_le d) x

end QG.Scalar.Measurements.Stations
