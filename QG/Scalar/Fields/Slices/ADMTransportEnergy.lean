import QG.Scalar.Fields.Slices.ADMWaitSupport
import QG.Scalar.Fields.Slices.ADMScalarWave

/-! Energy of a finite homogeneous gradient-defect transport system. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.Gauge (d4_mul d4_sum)

/-- The only lower terms in the energy of the gradient-defect transport. -/
def admGradientDefectCoupling (V : Four → Axis → ℝ) (D : Axis → Function4)
    (p : Four) (i j : Axis) : ℝ :=
  2 * D i p * (d4 (fun q => V q j) i.succ p * D j p) -
    d4 (fun q => V q i) i.succ p * (D j p ^ 2)

theorem admGradientDefect_energy {V : Four → Axis → ℝ} {D : Axis → Function4} {p : Four}
    (hV : ∀ i, DifferentiableAt ℝ (fun q => V q i) p)
    (hD : ∀ i, DifferentiableAt ℝ (D i) p)
    (hEq : ∀ i, admNormalD V (D i) p =
      ∑ j, d4 (fun q => V q j) i.succ p * D j p) :
    let E : Function4 := fun q => ∑ i, D i q ^ 2
    d4 E 0 p + (∑ k : Axis, d4 (fun q => -(V q k) * E q) k.succ p) =
      ∑ i, ∑ j, admGradientDefectCoupling V D p i j := by
  intro E
  have hEd : DifferentiableAt ℝ E p :=
    DifferentiableAt.fun_sum fun i _ => (hD i).pow 2
  have hE (i : Index) : d4 E i p = ∑ k, 2 * D k p * d4 (D k) i p := by
    rw [show E = (fun q => ∑ k : Axis, D k q * D k q) by funext q; simp [E, pow_two]]
    rw [d4_sum (f := fun k q => D k q * D k q) _ (fun k _ => (hD k).mul (hD k)) i]
    have hd (k : Axis) := d4_mul (hD k) (hD k) i
    simp_rw [hd]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hF (k : Axis) : d4 (fun q => -(V q k) * E q) k.succ p =
      -(d4 (fun q => V q k) k.succ p * E p) - V p k * d4 E k.succ p := by
    rw [d4_mul (f := fun q => -V q k) (hV k).neg hEd]
    have hn : d4 (fun q => -(V q k)) k.succ p = -d4 (fun q => V q k) k.succ p := by
      unfold d4
      rw [fderiv_fun_neg, neg_apply]
    rw [hn]
    ring
  have hMain : d4 E 0 p - (∑ k : Axis, V p k * d4 E k.succ p) =
      ∑ i, 2 * D i p * admNormalD V (D i) p := by
    simp only [hE, admNormalD, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hF, admGradientDefectCoupling, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [show d4 E 0 p + (-(∑ k : Axis, d4 (fun q => V q k) k.succ p * E p) -
      ∑ k : Axis, V p k * d4 E k.succ p) =
        (d4 E 0 p - ∑ k : Axis, V p k * d4 E k.succ p) -
          ∑ k : Axis, d4 (fun q => V q k) k.succ p * E p by ring]
  rw [hMain]
  simp only [hEq, E, Finset.mul_sum]

theorem admGradientDefect_coupling_bound {V : Four → Axis → ℝ} (D : Axis → Function4)
    {p : Four} {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ i j : Axis, |d4 (fun q => V q j) i.succ p| ≤ M) (i j : Axis) :
    |admGradientDefectCoupling V D p i j| ≤ (4 * M) / 2 * (D i p ^ 2 + D j p ^ 2) := by
  have habs : 2 * |D i p| * |D j p| ≤ D i p ^ 2 + D j p ^ 2 := by
    nlinarith only [sq_nonneg (|D i p| - |D j p|), sq_abs (D i p), sq_abs (D j p)]
  have hfirst :
      |2 * D i p * (d4 (fun q => V q j) i.succ p * D j p)| ≤
        M * (D i p ^ 2 + D j p ^ 2) := by
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = |d4 (fun q => V q j) i.succ p| * (2 * |D i p| * |D j p|) := by ring
      _ ≤ M * (2 * |D i p| * |D j p|) :=
        mul_le_mul_of_nonneg_right (hV i j) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left habs hM
  have hsecond :
      |d4 (fun q => V q i) i.succ p * D j p ^ 2| ≤ M * D j p ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (D j p))]
    exact mul_le_mul_of_nonneg_right (hV i i) (sq_nonneg _)
  unfold admGradientDefectCoupling
  refine (abs_sub _ _).trans ((add_le_add hfirst hsecond).trans ?_)
  nlinarith only [mul_nonneg hM (sq_nonneg (D i p))]

end QG.Scalar.Fields
