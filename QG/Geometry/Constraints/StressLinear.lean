import QG.Geometry.Constraints.GaugeExpression

/-! The curvature part of the unit stress after its flat trace is removed. -/

noncomputable section

open Filter Matrix

namespace QG.Geometry

open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h : E → Metric3}

private theorem curvature_trace_split (B : Mat3) (v γ S : ℝ) (R : Axis → Axis → ℝ)
    (F : Axis → ℝ) :
    (∑ i, (((∑ k, ∑ l, (v * B i k * B i l - kr i k * kr i l) * R k l) -
      (v * B i i - 1) * S / 2) + (R i i - F i - (S - ∑ j, F j) / 2))) / γ =
    (∑ i, v / γ * ((∑ k, ∑ l, B i k * B i l * R k l) - B i i * S / 2)) +
      (∑ i, F i) / (2 * γ) := by
  have hKr (i : Axis) : (∑ k, ∑ l, kr i k * kr i l * R k l) = R i i := by
    simp [kr, ite_mul]
  have hPart (i : Axis) : (∑ k, ∑ l, (v * B i k * B i l - kr i k * kr i l) * R k l) =
      v * (∑ k, ∑ l, B i k * B i l * R k l) - R i i := by
    simp only [sub_mul, Finset.sum_sub_distrib, hKr]
    simp only [Finset.mul_sum, mul_assoc]
  have hPoint (i : Axis) :
      (∑ k, ∑ l, (v * B i k * B i l - kr i k * kr i l) * R k l) - (v * B i i - 1) * S / 2 +
        (R i i - F i - (S - ∑ j, F j) / 2) =
      v * ((∑ k, ∑ l, B i k * B i l * R k l) - B i i * S / 2) - (F i - (∑ j, F j) / 2) := by
    rw [hPart]
    ring
  have hFlat : (∑ i, (F i - (∑ j, F j) / 2)) = -(∑ j, F j) / 2 := by
    norm_num [Finset.sum_sub_distrib, Axis, nsmul_eq_mul]
    ring
  calc
    _ = (∑ i, (v * ((∑ k, ∑ l, B i k * B i l * R k l) - B i i * S / 2) -
          (F i - (∑ j, F j) / 2))) / γ :=
      congrArg (· / γ) (Finset.sum_congr rfl fun i _ => hPoint i)
    _ = _ := by
      rw [Finset.sum_sub_distrib, hFlat, neg_div, sub_neg_eq_add, add_div, Finset.sum_div]
      refine congrArg₂ (· + ·) ?_ ?_
      · exact Finset.sum_congr rfl fun i _ => by ring
      · rw [div_div]

/-- The linear curvature contribution to the Euclidean trace of the unit stress is
minus the flat scalar curvature divided by `2 * c.gamma`. -/
theorem MetricGerm.unit_curvature (H : MetricGerm s h) (c : Constants) :
    SobGerm s 2 true (fun y x =>
      let B := (h y x)⁻¹
      let v := Real.sqrt (h y x).det
      (∑ i, v / c.gamma * ((∑ k, ∑ l, B i k * B i l * ricci3 (h y) x k l) -
        B i i * scalar3 (h y) x / 2)) + (∑ i, flatRicci (h y) i i x) / (2 * c.gamma)) := by
  let B (y : E) (x : Space3) := (h y x)⁻¹
  let v (y : E) (x : Space3) := Real.sqrt (h y x).det
  let P (i k l : Axis) (y : E) (x : Space3) := v y x * B y x i k * B y x i l
  let Q (i : Axis) (y : E) (x : Space3) := v y x * B y x i i
  have hP (i k l : Axis) : WithConstant s (P i k l) :=
    ((H.density.down.down.mul (H.inverse i k).down.down).mul (H.inverse i l).down.down)
  have hQ (i : Axis) : WithConstant s (Q i) := H.density.down.down.mul (H.inverse i i).down.down
  have hP0 (i k l : Axis) (x : Space3) : P i k l 0 x = kr i k * kr i l := by
    simp [P, B, v, H.origin, Matrix.one_apply, kr]
  have hQ0 (i : Axis) (x : Space3) : Q i 0 x = 1 := by simp [Q, B, v, H.origin]
  let term (i k l : Axis) (y : E) (x : Space3) :=
    (P i k l y x - kr i k * kr i l) * ricci3 (h y) x k l
  have hTerm (i k l : Axis) : SobGerm s 2 true (term i k l) := by
    have hDelta : SobGerm s 0 false (fun y x => P i k l y x - kr i k * kr i l) :=
      (hP i k l).subtract (hP0 i k l)
    have hProd := hDelta.mul (H.ricci k l)
    rw [show (0 : ℕ) + 2 = 2 by decide] at hProd
    exact hProd
  have hRicci (i : Axis) : SobGerm s 2 true (fun y x =>
      ∑ k, ∑ l, term i k l y x) :=
    SobGerm.sum (u := fun k y x => ∑ l, term i k l y x) Finset.univ fun k _ =>
      SobGerm.sum (u := term i k) Finset.univ fun l _ => hTerm i k l
  have hScalar (i : Axis) : SobGerm s 2 true (fun y x => (Q i y x - 1) * scalar3 (h y) x) := by
    have hDelta : SobGerm s 0 false (fun y x => Q i y x - 1) := (hQ i).subtract (hQ0 i)
    have hProd := hDelta.mul H.scalar
    rw [show (0 : ℕ) + 2 = 2 by decide] at hProd
    exact hProd
  have hSum : SobGerm s 2 true (fun y x =>
      ∑ i, (((∑ k, ∑ l, term i k l y x) -
        (Q i y x - 1) * scalar3 (h y) x / 2) +
        (ricciError (h y) i i x - scalarError (h y) x / 2))) :=
    SobGerm.sum Finset.univ fun i _ => ((hRicci i).sub ((hScalar i).div_const 2)).add
      ((H.ricci_error i i).sub (H.scalar_error.div_const 2))
  apply (hSum.div_const c.gamma).congr
  apply Filter.Eventually.of_forall
  intro y
  funext x
  simpa only [term, P, Q, ricciError, scalarError] using
    curvature_trace_split (B y x) (v y x) c.gamma (scalar3 (h y) x) (ricci3 (h y) x)
      (fun i => flatRicci (h y) i i x)

end QG.Geometry
