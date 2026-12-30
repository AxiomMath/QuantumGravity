import QG.Geometry.Hamiltonian.MatrixRay
import QG.Geometry.Hamiltonian.CurvatureBulk

/-! Taylor coefficients of the curvature terms for a quadratic trace shift. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

private theorem dot3_left_one (R : Mat3) : dot3 1 R = R.trace := by
  simp [dot3, Matrix.trace, Matrix.one_apply, ite_mul]

private theorem dot3_left_add (A B R : Mat3) : dot3 (A + B) R = dot3 A R + dot3 B R := by
  simp [dot3, add_mul, Finset.sum_add_distrib]

private theorem dot3_left_smul (u : ℝ) (A R : Mat3) : dot3 (u • A) R = u * dot3 A R := by
  simp [dot3, mul_assoc, ← Finset.mul_sum]

theorem dot3_coeff {A R : ℝ → Mat3} (hA : RayMat A) (hR : RayMat R) (n : ℕ) :
    rayCoeff n (fun t => dot3 (A t) (R t)) =
      ∑ k ∈ Finset.range (n + 1), dot3 (matCoeff k A) (matCoeff (n - k) R) := by
  change rayCoeff n (fun t => ∑ i, ∑ j, A t i j * R t i j) =
    ∑ k ∈ Finset.range (n + 1), ∑ i, ∑ j, matCoeff k A i j * matCoeff (n - k) R i j
  calc
    _ = ∑ i, ∑ j, ∑ k ∈ Finset.range (n + 1),
          matCoeff k A i j * matCoeff (n - k) R i j := by
      rw [rayCoeff_sum (F := fun i t => ∑ j, A t i j * R t i j) n _
        (fun i _ => Finset.analyticAt_fun_sum _ fun j _ => (hA i j).mul (hR i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rayCoeff_sum (F := fun j t => A t i j * R t i j) n _
        (fun j _ => (hA i j).mul (hR i j))]
      exact Finset.sum_congr rfl fun j _ => rayCoeff_mul n (hA i j) (hR i j)
    _ = ∑ i, ∑ k ∈ Finset.range (n + 1), ∑ j,
          matCoeff k A i j * matCoeff (n - k) R i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem mul_coeff_of_vanishing {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf1 : rayCoeff 1 f = 0) (hg1 : rayCoeff 1 g = 0) {n : ℕ} (hn : n ≤ 4) :
    rayCoeff n (fun t => f t * g t) = if n = 4 then rayCoeff 2 f * rayCoeff 2 g else 0 := by
  rw [rayCoeff_mul n hf hg]
  interval_cases n <;> norm_num [Finset.sum_range_succ, rayCoeff_zero, hf0, hg0, hf1, hg1]

private def connQuadratic (D : Axis → Axis → Axis → ℝ) : Mat3 :=
  Matrix.of fun i j => ∑ k, ∑ l, (D k j l * D l i k - D k k l * D l i j)

private theorem connBulk_coeff {C : ℝ → Mat3} {D : ℝ → Axis → Axis → Axis → ℝ}
    (hC : RayMat C) (hD : ∀ a i j, AnalyticAt ℝ (fun t => D t a i j) 0)
    (hC0 : C 0 = 1) (hD0 : D 0 = 0) (hD1 : ∀ a i j, rayCoeff 1 (fun t => D t a i j) = 0)
    {n : ℕ} (hn : n ≤ 4) :
    rayCoeff n (fun t => connBulk (C t) (D t)) =
      if n = 4 then connBulk 1 (fun a i j => rayCoeff 2 (fun t => D t a i j)) else 0 := by
  let H (t : ℝ) : Mat3 := connQuadratic (D t)
  let D₂ (a i j : Axis) : ℝ := rayCoeff 2 (fun t => D t a i j)
  have hTerm (i j k l : Axis) :
      AnalyticAt ℝ (fun t => D t k j l * D t l i k - D t k k l * D t l i j) 0 :=
    ((hD k j l).mul (hD l i k)).sub ((hD k k l).mul (hD l i j))
  have hRow (i j k : Axis) :
      AnalyticAt ℝ (fun t => ∑ l, (D t k j l * D t l i k - D t k k l * D t l i j)) 0 :=
    Finset.analyticAt_fun_sum _ fun l _ => hTerm i j k l
  have hH : RayMat H := by
    intro i j
    change AnalyticAt ℝ (fun t => ∑ k, ∑ l, (D t k j l * D t l i k - D t k k l * D t l i j)) 0
    exact Finset.analyticAt_fun_sum _ fun k _ => hRow i j k
  have hD0' (a i j : Axis) : D 0 a i j = 0 := by simp [hD0]
  have hProd (a i j b k l : Axis) {m : ℕ} (hm : m ≤ 4) :
      rayCoeff m (fun t => D t a i j * D t b k l) =
        if m = 4 then D₂ a i j * D₂ b k l else 0 :=
    mul_coeff_of_vanishing (hD a i j) (hD b k l) (hD0' a i j) (hD0' b k l)
      (hD1 a i j) (hD1 b k l) hm
  have hHcoeff (m : ℕ) (hm : m ≤ 4) :
      matCoeff m H = if m = 4 then connQuadratic D₂ else 0 := by
    ext i j
    change rayCoeff m (fun t => ∑ k, ∑ l, (D t k j l * D t l i k - D t k k l * D t l i j)) = _
    rw [rayCoeff_sum (F := fun k t => ∑ l, (D t k j l * D t l i k - D t k k l * D t l i j))
      m _ (fun k _ => hRow i j k)]
    have hInner (k : Axis) :
        rayCoeff m (fun t => ∑ l, (D t k j l * D t l i k - D t k k l * D t l i j)) =
          ∑ l, ((if m = 4 then D₂ k j l * D₂ l i k else 0) -
            (if m = 4 then D₂ k k l * D₂ l i j else 0)) := by
      rw [rayCoeff_sum (F := fun l t => D t k j l * D t l i k - D t k k l * D t l i j)
        m _ (fun l _ => hTerm i j k l)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [rayCoeff_sub (f := fun t => D t k j l * D t l i k)
        (g := fun t => D t k k l * D t l i j) m
        ((hD k j l).mul (hD l i k)) ((hD k k l).mul (hD l i j)),
        hProd k j l l i k hm, hProd k k l l i j hm]
    simp only [hInner]
    by_cases h : m = 4 <;> simp [h, connQuadratic]
  change rayCoeff n (fun t => dot3 (C t) (H t)) =
    if n = 4 then dot3 1 (connQuadratic D₂) else 0
  rw [dot3_coeff hC hH]
  by_cases h : n = 4
  · subst n
    rw [ite_eq_left rfl, Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, matCoeff_zero, hC0, hHcoeff 4 (by decide), ite_eq_left rfl]
    · intro k _ hk
      rw [hHcoeff _ (by omega), ite_eq_right (by omega)]
      simp [dot3]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hHcoeff _ (by omega), ite_eq_right (by omega)]
    simp [dot3]

private theorem connBulk_conformal (b : Axis → ℝ) :
    connBulk 1 (fun a i j => (b i * kr a j + b j * kr a i - b a * kr i j) / 2) =
      (∑ i, (b i)^2) / 2 := by
  norm_num [connBulk, Matrix.one_apply, Fin.sum_univ_three, kr]
  ring

/-- The curvature difference starts at order four for a quadratic trace shift. -/
theorem curvature_ray_coeff {C A R : ℝ → Mat3} {D : ℝ → Axis → Axis → Axis → ℝ}
    (hC : RayMat C) (hA : RayMat A) (hR : RayMat R)
    (hD : ∀ a i j, AnalyticAt ℝ (fun t => D t a i j) 0)
    {U V : ℝ} {Q : Mat3} {b : Axis → ℝ} (hC0 : C 0 = 1) (hA0 : A 0 = 0)
    (hA1 : matCoeff 1 A = 0) (hA2 : matCoeff 2 A = (U / 2) • (1 : Mat3))
    (hA3 : matCoeff 3 A = (V / 2) • (1 : Mat3) + (U / 2) • Q)
    (hR0 : R 0 = 0) (hR1 : (matCoeff 1 R).trace = 0)
    (hD0 : D 0 = 0) (hD1 : ∀ a i j, rayCoeff 1 (fun t => D t a i j) = 0)
    (hD2 : ∀ a i j, rayCoeff 2 (fun t => D t a i j) =
      (b i * kr a j + b j * kr a i - b a * kr i j) / 2) :
    (∀ n < 4, rayCoeff n (fun t => dot3 (A t) (R t) + connBulk (C t) (D t)) = 0) ∧
    rayCoeff 4 (fun t => dot3 (A t) (R t) + connBulk (C t) (D t)) =
      U / 2 * ((matCoeff 2 R).trace + dot3 Q (matCoeff 1 R)) + (∑ i, (b i)^2) / 2 := by
  have hDot : AnalyticAt ℝ (fun t => dot3 (A t) (R t)) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => (hA i j).mul (hR i j)
  have hConn : AnalyticAt ℝ (fun t => connBulk (C t) (D t)) 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hC i j).mul (Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun l _ =>
        ((hD k j l).mul (hD l i k)).sub ((hD k k l).mul (hD l i j)))
  have hZeroLeft (B : Mat3) : dot3 0 B = 0 := by simp [dot3]
  have hZeroRight (B : Mat3) : dot3 B 0 = 0 := by simp [dot3]
  have hExpand (n : ℕ) (hn : n ≤ 4) :
      rayCoeff n (fun t => dot3 (A t) (R t) + connBulk (C t) (D t)) =
        (∑ k ∈ Finset.range (n + 1), dot3 (matCoeff k A) (matCoeff (n - k) R)) +
          if n = 4 then (∑ i, (b i)^2) / 2 else 0 := by
    rw [rayCoeff_add n hDot hConn, dot3_coeff hA hR, connBulk_coeff hC hD hC0 hD0 hD1 hn]
    simp only [hD2, connBulk_conformal]
  constructor
  · intro n hn
    rw [hExpand n (by omega)]
    interval_cases n <;>
      norm_num [Finset.sum_range_succ, matCoeff_zero, hA0, hA1, hA2, hR0, hR1,
        hZeroLeft, hZeroRight, dot3_left_smul, dot3_left_one]
  · rw [hExpand 4 (by decide)]
    norm_num [Finset.sum_range_succ, matCoeff_zero, hA0, hA1, hA2, hA3, hR0, hR1,
      hZeroLeft, hZeroRight, dot3_left_add, dot3_left_smul, dot3_left_one]
    ring

/-- The quadratic Taylor coefficient of the inverse metric contracted with the Ricci ray. -/
theorem ricci_ray_coeff_two {L R : ℝ → Mat3} (hL : RayMat L) (hR : RayMat R)
    {Q : Mat3} (hL0 : L 0 = 1) (hL1 : matCoeff 1 L = -Q) (hR0 : R 0 = 0) :
    rayCoeff 2 (fun t => dot3 (L t) (R t)) = (matCoeff 2 R).trace - dot3 Q (matCoeff 1 R) := by
  have hneg (B : Mat3) : dot3 (-Q) B = -dot3 Q B := by simp [dot3, Finset.sum_neg_distrib]
  have hzero (B : Mat3) : dot3 B 0 = 0 := by simp [dot3]
  rw [dot3_coeff hL hR 2]
  norm_num [Finset.sum_range_succ, matCoeff_zero, hL0, hL1, hR0, hzero, hneg,
    dot3_left_one, sub_eq_add_neg]

end QG.Geometry
