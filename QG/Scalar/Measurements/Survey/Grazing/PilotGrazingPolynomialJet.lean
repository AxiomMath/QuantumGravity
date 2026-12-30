import QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

/-! Weighted whole-space estimates for the literal odd polynomial tensor. -/

noncomputable section

open QG.ScalarModel
open scoped BigOperators ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private angular_0 angular_1 angular_2 from QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian

set_option autoImplicit false
set_option maxHeartbeats 800000

private def weight (k : ℕ) (x : Space3) : ℝ := (1 + ‖x‖)^k

private theorem weight_nonneg (k : ℕ) (x : Space3) : 0 ≤ weight k x := by
  unfold weight
  positivity

private structure WeightedJet (k m : ℕ) (A : ℝ) (f : Space3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∀ n ≤ m, ∀ x, weight k x * ‖iteratedFDeriv ℝ n f x‖ ≤ A

private theorem WeightedJet.weaken {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet (k+1) m A f) : WeightedJet k m A f := by
  refine ⟨h.smooth, fun n hn x => le_trans ?_ (h.bound n hn x)⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) (Nat.le_succ k)

private theorem WeightedJet.add {k m : ℕ} {A B : ℝ} {f g : Space3 → ℂ}
    (hf : WeightedJet k m A f) (hg : WeightedJet k m B g) :
    WeightedJet k m (A+B) (fun x => f x + g x) := by
  refine ⟨hf.smooth.add hg.smooth, fun n hn x => ?_⟩
  rw [fun_iteratedFDeriv_add_apply
    (hf.smooth.of_le (by simp)).contDiffAt (hg.smooth.of_le (by simp)).contDiffAt]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg k x)).trans
    (by rw [mul_add]; exact add_le_add (hf.bound n hn x) (hg.bound n hn x))

private theorem WeightedJet.sub {k m : ℕ} {A B : ℝ} {f g : Space3 → ℂ}
    (hf : WeightedJet k m A f) (hg : WeightedJet k m B g) :
    WeightedJet k m (A+B) (fun x => f x - g x) := by
  refine ⟨hf.smooth.sub hg.smooth, fun n hn x => ?_⟩
  rw [fun_iteratedFDeriv_sub_apply
    (hf.smooth.of_le (by simp)).contDiffAt (hg.smooth.of_le (by simp)).contDiffAt]
  calc
    _ ≤ weight k x * (_ + _) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_nonneg k x)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hf.bound n hn x) (hg.bound n hn x)

private theorem WeightedJet.axisSum {k m : ℕ} {A : ℝ} {f : Axis → Space3 → ℂ}
    (h : ∀ i, WeightedJet k m A (f i)) : WeightedJet k m (3*A) (fun x => ∑ i : Axis, f i x) := by
  refine ⟨ContDiff.sum (fun i _ => (h i).smooth), fun n hn x => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((h i).smooth.of_le (by simp)).contDiffAt)]
  calc
    _ ≤ weight k x * ∑ i : Axis, ‖iteratedFDeriv ℝ n (f i) x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg k x)
    _ = ∑ i : Axis, weight k x * ‖iteratedFDeriv ℝ n (f i) x‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Axis, A := Finset.sum_le_sum fun i _ => (h i).bound n hn x
    _ = _ := by simp

private theorem WeightedJet.derivative {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet k (m+1) A f) (i : Axis) : WeightedJet k m A (grazingD i f) := by
  refine ⟨grazingD_smooth h.smooth i, fun n hn x => ?_⟩
  have hD := norm_iteratedFDeriv_clm_apply_const (c := axis i) (x := x) (n := n)
    ((h.smooth.fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)
  rw [norm_iteratedFDeriv_fderiv, show ‖axis i‖ = 1 by simp [axis], one_mul] at hD
  exact (mul_le_mul_of_nonneg_left hD (weight_nonneg k x)).trans
    (h.bound (n+1) (Nat.succ_le_succ hn) x)

private theorem coordinate_bound (i : Axis) (n : ℕ) (x : Space3) :
    ‖iteratedFDeriv ℝ n (grazingCoordinate i) x‖ ≤ 1 + ‖x‖ := by
  let L : Space3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hL : grazingCoordinate i = (L : Space3 → ℂ) := rfl
  have hPoint (X : Space3) : ‖L X‖ ≤ ‖X‖ := by
    change ‖(X i : ℂ)‖ ≤ ‖X‖
    rw [Complex.norm_real]
    exact PiLp.norm_apply_le X i
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_zero, hL]
    exact (hPoint x).trans (le_add_of_nonneg_left zero_le_one)
  | succ n =>
    rw [hL, ← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (L : Space3 → ℂ) = fun _ => L from funext fun _ => L.fderiv]
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (L.opNorm_le_bound zero_le_one (fun X => by simpa only [one_mul] using hPoint X)).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    | succ n =>
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply, norm_zero]
      positivity

private theorem WeightedJet.coordinate {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet (k+1) m A f) (i : Axis) :
    WeightedJet k m ((2:ℝ)^m*A) (fun x => grazingCoordinate i x * f x) := by
  refine ⟨(grazingCoordinate_smooth i).mul h.smooth, fun n hn x => ?_⟩
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_mul_le (grazingCoordinate_smooth i) h.smooth x (by simp))
    (weight_nonneg k x)).trans ?_
  calc
    _ = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
          (weight k x * ‖iteratedFDeriv ℝ j (grazingCoordinate i) x‖ *
            ‖iteratedFDeriv ℝ (n-j) f x‖) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * A := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ weight k x * (1+‖x‖) * ‖iteratedFDeriv ℝ (n-j) f x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coordinate_bound i j x)
            (weight_nonneg k x)) (norm_nonneg _)
        _ = weight (k+1) x * ‖iteratedFDeriv ℝ (n-j) f x‖ := by rw [weight, weight, pow_succ]
        _ ≤ A := h.bound (n-j) ((Nat.sub_le n j).trans hn) x
    _ ≤ _ := by
      have hChoose : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = (2 : ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      have hA := (mul_nonneg (weight_nonneg (k+1) x) (norm_nonneg _)).trans (h.bound 0 (Nat.zero_le m) x)
      rw [← Finset.sum_mul, hChoose]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hA

private theorem WeightedJet.twice {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet k m A f) : WeightedJet k m (2*A) (fun x => 2 * f x) := by
  have h' := h.add h
  simpa only [← two_mul] using h'

private theorem WeightedJet.eulerShift {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet (k+1) (m+1) A f) :
    WeightedJet k m (2*A + 3*((2:ℝ)^m*A)) (grazingEulerShift f) := by
  have h0 : WeightedJet k m A f :=
    ⟨h.smooth, fun n hn x => h.weaken.bound n (hn.trans (Nat.le_succ m)) x⟩
  exact h0.twice.add (WeightedJet.axisSum fun i => (h.derivative i).coordinate i)

private theorem WeightedJet.angular {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet (k+1) (m+1) A f) (i : Axis) :
    WeightedJet k m ((2:ℝ)^m*A + (2:ℝ)^m*A) (grazingAngular i f) := by
  have hD (a b : Axis) := (h.derivative b).coordinate a
  fin_cases i
  · change WeightedJet k m _ (grazingAngular 0 f)
    rw [angular_0]
    exact (hD 1 2).sub (hD 2 1)
  · change WeightedJet k m _ (grazingAngular 1 f)
    rw [angular_1]
    exact (hD 2 0).sub (hD 0 2)
  · change WeightedJet k m _ (grazingAngular 2 f)
    rw [angular_2]
    exact (hD 0 1).sub (hD 1 0)

private theorem WeightedJet.laplace {k m : ℕ} {A : ℝ} {f : Space3 → ℂ}
    (h : WeightedJet k (m+2) A f) : WeightedJet k m (3*A) (grazingLaplace f) :=
  WeightedJet.axisSum fun i => (h.derivative i).derivative i

theorem pilotGrazingPolynomialJet :
    ∃ C ≥ (1:ℝ), ∀ {f : Space3 → ℂ}, ContDiff ℝ ∞ f →
      ∀ {A : ℝ}, 0 ≤ A →
      (∀ n : ℕ, n ≤ 4 → ∀ x, (1+‖x‖)^6 * ‖iteratedFDeriv ℝ n f x‖ ≤ A) →
      ∀ i j : Axis, ∀ n : ℕ, n ≤ 1 → ∀ x,
        (1+‖x‖)^4 * ‖iteratedFDeriv ℝ n (grazingPolynomialTensor i j f) x‖ ≤ C*A := by
  refine ⟨464, by norm_num, fun {f} hf {A} _ h i j n hn x => ?_⟩
  have h0 : WeightedJet 6 4 A f := ⟨hf, h⟩
  have hEuler : WeightedJet 5 3 (26*A) (grazingEulerShift f) := by
    convert (WeightedJet.eulerShift h0 : WeightedJet 5 3 _ _) using 1
    ring
  have hLaplace : WeightedJet 6 2 (3*A) (grazingLaplace f) := h0.laplace
  have hFirst (a b : Axis) :
      WeightedJet 4 1 (208*A) (grazingD a (grazingAngular b (grazingEulerShift f))) := by
    convert ((hEuler.angular b).derivative a : WeightedJet 4 1 _ _) using 1
    ring
  have hSecond (a b : Axis) :
      WeightedJet 4 1 (24*A) (fun X => grazingCoordinate a X * grazingAngular b (grazingLaplace f) X) := by
    convert ((hLaplace.angular b).coordinate a : WeightedJet 4 1 _ _) using 1
    ring
  have hTotal := ((hFirst i j).add (hFirst j i)).sub ((hSecond i j).add (hSecond j i))
  have hC : 208*A + 208*A + (24*A + 24*A) = 464*A := by ring
  rw [hC] at hTotal
  exact hTotal.bound n hn x

end QG.Scalar.Measurements.Stations
