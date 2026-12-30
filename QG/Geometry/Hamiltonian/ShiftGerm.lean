import QG.Geometry.Hamiltonian.ShiftIntegral
import QG.Geometry.Constraints.MetricGerm

/-! Analytic decay and integration of the two-metric curvature difference. -/

noncomputable section
open Filter Matrix MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {h g : ℝ → Metric3}

private theorem densInv_germ {s : ℕ} (H : MetricGerm s h) (i j : Axis) :
    WithConstant (s+2) (fun t x => densInv (h t) x i j) :=
  H.density.mul (H.inverse i j)

theorem shift_decay (H : MetricGerm 5 h) (G : MetricGerm 5 g) :
    Decay 14 (fun t => shiftCurv (h t) (g t)) := by
  have hDelta (i j : Axis) : Decay 3 (fun t x => (densInv (h t) x - densInv (g t) x) i j) := by
    have hdiff := (densInv_germ H i j).sub (densInv_germ G i j)
    have hz (x : Space3) : densInv (h 0) x i j - densInv (g 0) x i j = 0 := by
      rw [densInv, densInv, H.origin, G.origin, sub_self]
    simpa only [Matrix.sub_apply, sub_zero] using (hdiff.subtract hz).decay
  let A (a i j : Axis) (t : ℝ) (x : Space3) := gamma3 (h t) x a i j - gamma3 (g t) x a i j
  have hA (a i j : Axis) : Decay 7 (A a i j) :=
    Decay.sub (H.connection a i j).decay (G.connection a i j).decay
  let R (i j : Axis) (t : ℝ) (x : Space3) :=
    (densInv (h t) x - densInv (g t) x) i j * ricci3 (g t) x i j
  have hR (i j : Axis) : Decay (3+11) (R i j) :=
    Decay.mul (d := 3) (e := 11) (hDelta i j) (G.ricci i j).decay
  have hRicci : Decay 14 (fun t x => ∑ i, ∑ j, R i j t x) :=
    Decay.sum Finset.univ fun i _ => Decay.sum (u := R i) Finset.univ fun j _ => hR i j
  let K (i j k l : Axis) (t : ℝ) (x : Space3) :=
    A k j l t x * A l i k t x - A k k l t x * A l i j t x
  have hK (i j k l : Axis) : Decay (7+7) (K i j k l) :=
    Decay.sub (Decay.mul (hA k j l) (hA l i k)) (Decay.mul (hA k k l) (hA l i j))
  let Q (i j : Axis) (t : ℝ) (x : Space3) :=
    densInv (h t) x i j * ∑ k, ∑ l, K i j k l t x
  have hQ (i j : Axis) : Decay (0+14) (Q i j) := by
    have hsum : Decay 14 (fun t x => ∑ k, ∑ l, K i j k l t x) :=
      Decay.sum Finset.univ fun k _ => Decay.sum (u := K i j k) Finset.univ fun l _ => hK i j k l
    exact Decay.mul (densInv_germ H i j).decay hsum
  have hConn : Decay 14 (fun t x => ∑ i, ∑ j, Q i j t x) :=
    Decay.sum Finset.univ fun i _ => Decay.sum (u := Q i) Finset.univ fun j _ => hQ i j
  exact (hRicci.add hConn).congr (.of_forall fun _ => rfl)

private theorem shift_metric_data (H : MetricGerm 5 h) :
    ∀ᶠ t in 𝓝 0, MatSmooth 2 (h t) ∧ (∀ x, 0 < (h t x).det) ∧
      MetricEnd (h t) ∧ MetricEnd (fun x => (h t x)⁻¹) ∧
      EndApprox 0 (fun x => Real.sqrt (h t x).det) (fun _ => 1) ∧
      Integrable (curvatureRemainder (h t)) := by
  filter_upwards [H.smooth₂, H.positive_det, H.end_estimates, H.inverse_germ.end_estimates,
    H.volume_end, (H.remainder.improved.integral (by decide)).1] with t hm hp he hi hv hInt
  exact ⟨hm, hp, he, hi, hv, hInt⟩

theorem shift_integral_near (H : MetricGerm 5 h) (G : MetricGerm 5 g)
    (hs : ∀ t x, (h t x).IsSymm) (gs : ∀ t x, (g t x).IsSymm) :
    ∀ᶠ t in 𝓝 0, (∫ x, curvatureRemainder (h t) x) =
      (∫ x, curvatureRemainder (g t) x) + ∫ x, shiftCurv (h t) (g t) x := by
  filter_upwards [shift_metric_data H, shift_metric_data G, ((shift_decay H G).integral (by decide)).1]
    with t ht gt sInt
  obtain ⟨hm, hp, he, hi, hv, hInt⟩ := ht
  obtain ⟨gm, gp, ge, gi, gv, gInt⟩ := gt
  exact integral_curvatureRemainder_sub hm (hs t) hp he hi hv gm (gs t) gp ge gi gv hInt gInt sInt

end QG.Geometry
