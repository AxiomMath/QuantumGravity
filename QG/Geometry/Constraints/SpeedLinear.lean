import QG.Geometry.Constraints.GaugeExpression

/-! The remainder after subtracting the flat linear normal speed. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

private theorem contract_normal_speed (h P : Mat3) (r : ℝ) (i j : Axis) :
    (∑ a, ∑ b, (r * (h i a * h b j - h i j * h a b / 2)) * P a b) =
      r * ((h * P * h) i j - h i j * dot3 h P / 2) := by
  have hlower : (∑ a, ∑ b, (h i a * h b j) * P a b) = (h * P * h) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have htrace : (∑ a, ∑ b, (h i j * h a b / 2) * P a b) = h i j * dot3 h P / 2 := by
    have he (a b : Axis) : (h i j * h a b / 2) * P a b = (h i j / 2) * (h a b * P a b) := by
      ring
    simp only [he, ← Finset.mul_sum, dot3]
    ring
  calc
    _ = r * (∑ a, ∑ b, (h i a * h b j - h i j * h a b / 2) * P a b) := by
      simp only [Finset.mul_sum, mul_assoc r]
    _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib, hlower, htrace]

private theorem identity_dot3 (P : Mat3) : dot3 1 P = ∑ k, P k k := by
  unfold dot3
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.one_apply, ite_mul, eq_comm (a := k)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {z : E → Fields} {p : E → Potentials}

theorem FieldBounds.speed_linear (H : FieldBounds s z p) (c : Constants) (i j : Axis) :
    SobGerm (s+1) 1 true (fun y x =>
      let P := (z y).momentum c (p y) x
      normalSpeed c (z y) (p y) i j x - 2 * c.gamma * (P i j - kr i j * (∑ k, P k k) / 2)) := by
  let h (y : E) (x : Space3) := (z y).metric c (p y) x
  let P (y : E) (x : Space3) := (z y).momentum c (p y) x
  let M (a b : Axis) (y : E) (x : Space3) :=
    (Real.sqrt (h y x).det)⁻¹ * (h y x i a * h y x b j - h y x i j * h y x a b / 2)
  let M₀ (a b : Axis) :=
    (1 : Mat3) i a * (1 : Mat3) b j - (1 : Mat3) i j * (1 : Mat3) a b / 2
  have hM (a b : Axis) : WithConstant (s+1) (M a b) := by
    have hm := H.metric c
    have hfirst := (hm.entry i a).mul (hm.entry b j)
    have hsecond := ((hm.entry i j).mul (hm.entry a b)).mul (WithConstant.const _ (2 : ℝ)⁻¹)
    simpa only [M, h, div_eq_mul_inv] using (hm.inv_density.mul (hfirst.sub hsecond)).down
  have hdelta (a b : Axis) : SobGerm (s+1) 0 false (fun y x => M a b y x - M₀ a b) :=
    (hM a b).subtract fun x => by simp [M, M₀, h, H.metric_zero c]
  apply ((SobGerm.sum Finset.univ fun a _ => SobGerm.sum Finset.univ fun b _ =>
    (hdelta a b).mul (H.momentum c a b)).scale (2 * c.gamma)).congr
  refine .of_forall fun y => funext fun x => ?_
  change (2 * c.gamma) * (∑ a, ∑ b, (M a b y x - M₀ a b) * P y x a b) = _
  have hcurrent : (∑ a, ∑ b, M a b y x * P y x a b) =
      (Real.sqrt (h y x).det)⁻¹ * ((h y x * P y x * h y x) i j - h y x i j * dot3 (h y x) (P y x) / 2) :=
    contract_normal_speed (h y x) (P y x) _ i j
  have hflat : (∑ a, ∑ b, M₀ a b * P y x a b) = P y x i j - kr i j * (∑ k, P y x k k) / 2 := by
    simpa only [M₀, one_mul, Matrix.one_mul, Matrix.mul_one, identity_dot3, Matrix.one_apply, kr] using
      contract_normal_speed 1 (P y x) 1 i j
  rw [show (∑ a, ∑ b, (M a b y x - M₀ a b) * P y x a b) =
      (∑ a, ∑ b, M a b y x * P y x a b) - ∑ a, ∑ b, M₀ a b * P y x a b by
    simp only [sub_mul, Finset.sum_sub_distrib], hcurrent, hflat]
  unfold normalSpeed
  change _ = (2 * c.gamma) * ((h y x * P y x * h y x) i j -
    h y x i j * dot3 (h y x) (P y x) / 2) / Real.sqrt (h y x).det -
      (2 * c.gamma) * (P y x i j - kr i j * (∑ k, P y x k k) / 2)
  ring

end QG.Geometry
