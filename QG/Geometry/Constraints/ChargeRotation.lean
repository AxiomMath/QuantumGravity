import QG.Geometry.Constraints.LabelRotation
import QG.Geometry.Constraints.VectorRotation
import QG.Geometry.Constraints.WeightedCharges
import QG.Geometry.Constraints.SimilaritySpace

/-! Momentum and ADM values under affine spatial similarities. -/

noncomputable section

open Matrix MeasureTheory

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

private theorem inverse_length_volume : T.length⁻¹ ^ 2 * T.length ^ 3 = T.length := by
  rw [pow_succ T.length 2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ T.positive.ne',
    one_pow, one_mul]

private theorem translation_data (z : Fields) (hφ : Differentiable ℝ z.phi)
    (hq : MatSmooth 1 (fun y => Matrix.of fun i j => z.q i j y)) (a : Axis) (x : Space3) :
    (T.data z).translation a x =
      T.length⁻¹ ^ 2 * T.vec (fun b => z.translation b (T.point x)) a := by
  let y := T.point x
  let P : Mat3 := Matrix.of fun i j => z.p i j y
  let D : Axis → Axis → Axis → ℝ := fun b i j => partialD (z.q i j) b y
  let v : Axis → ℝ := fun b => partialD z.phi b y
  let m : Axis → ℝ := fun b => ∑ i, ∑ j, z.p i j y * D b i j
  have hD (i j : Axis) : partialD ((T.data z).q i j) a x = T.length⁻¹ * T.conn D a i j :=
    T.entry_metric hq x a i j
  have hs : (T.data z).pi x * partialD (T.data z).phi a x =
      T.length⁻¹ ^ 2 * T.vec (z.pi y • v) a := by
    change (T.length⁻¹ * z.pi y) * partialD (z.phi ∘ T.point) a x = _
    rw [T.partial_pull (hφ y) a, T.vec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hm : (∑ i, ∑ j, (T.data z).p i j x * partialD ((T.data z).q i j) a x) =
      T.length⁻¹ ^ 2 * T.vec m a := by
    calc
      _ = T.length⁻¹ ^ 2 * ∑ i, ∑ j, T.conn D a i j * T.mat P i j := by
        simp only [hD, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change (T.length⁻¹ * T.mat P i j) * (T.length⁻¹ * T.conn D a i j) = _
        ring
      _ = _ := by
        rw [T.conn_contract]
        have h : (fun b => ∑ i, ∑ j, D b i j * P i j) = m := by
          funext b
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [h]
  change (T.data z).pi x * partialD (T.data z).phi a x +
    (∑ i, ∑ j, (T.data z).p i j x * partialD ((T.data z).q i j) a x) =
    T.length⁻¹ ^ 2 * T.vec (z.pi y • v + m) a
  rw [hs, hm, T.vec_add, Pi.add_apply, mul_add]

private theorem momentum_data (z : Fields) (hφ : Differentiable ℝ z.phi)
    (hq : MatSmooth 1 (fun y => Matrix.of fun i j => z.q i j y))
    (hi : ∀ b, Integrable (z.translation b)) :
    (T.data z).momentum3 = T.length • T.rotation z.momentum3 := by
  ext a
  change -(∫ x : Space3, (T.data z).translation a x) =
    T.length * T.rotation z.momentum3 a
  let G : Function3 := fun y => T.vec (fun b => z.translation b y) a
  have h : (T.data z).translation a = fun x => T.length⁻¹ ^ 2 * G (T.point x) :=
    funext fun x => T.translation_data z hφ hq a x
  rw [T.rotation_vec, h, integral_const_mul, T.integral_pull G, ← mul_assoc,
    T.inverse_length_volume]
  have hG : (∫ y, G y) = ∑ b, T.R a b * ∫ y, z.translation b y := by
    change (∫ y : Space3, ∑ b, T.R a b * z.translation b y) = _
    rw [integral_finsetSum _ (fun b _ => (hi b).const_mul _)]
    simp only [integral_const_mul]
  rw [hG]
  change -(T.length * ∑ b, T.R a b * ∫ y, z.translation b y) =
    T.length * ∑ b, T.R a b * -(∫ y, z.translation b y)
  simp only [mul_neg, Finset.sum_neg_distrib]

theorem weighted_translation {s : ℕ} (Z : FreeData s) (b : Axis) :
    Integrable ((readData Z).translation b) := by
  have h (p : Sob (s+2) 1) (q : Sob (s+3) 0) :
      Integrable (fun x => sobValue (s+1) 1 p x * partialD (sobValue (s+2) 0 q) b x) := by
    rw [sobValue_deriv]
    exact ((sobValue_falls _ _ p).mul (sobValue_falls _ _ _)).integrable (by decide)
  exact (h Z.2.2 Z.1.2).fun_add (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => h (Z.2.1 i j) (Z.1.1 i j))

theorem momentum_weighted {s : ℕ} (Z : FreeData s) :
    (readData (T.rotateData s Z)).momentum3 = T.length • T.rotation (readData Z).momentum3 := by
  rw [T.read_rotateData]
  exact T.momentum_data (readData Z) ((sobValue_smooth _ _ Z.1.2).differentiable (by simp))
    (fun i j => (sobValue_smooth _ _ (Z.1.1 i j)).of_le
      (by exact_mod_cast (show 1 ≤ s+2 by omega))) (weighted_translation Z)

/-- The translation generator transforms as a vector with one factor of length. -/
theorem momentum_act (z : Label) : momentum3 (T.act z) = T.length • T.rotation (momentum3 z) := by
  simpa only [T.rotateData_label, readData_include, fields_momentum] using
    T.momentum_weighted (includeLabel 5 z)

/-- The ADM value scales by the length of the similarity. -/
theorem adm_potentials (c : Constants) {p : Potentials} (hu : ContDiff ℝ 2 p.u) :
    adm c (T.potentials p) = T.length * adm c p := by
  have h : grad2 (T.potentials p).u = fun x => T.length⁻¹ ^ 2 * grad2 p.u (T.point x) :=
    funext (T.grad2_pull hu)
  rw [adm, adm, h, integral_const_mul, T.integral_pull (grad2 p.u),
    ← mul_assoc (T.length⁻¹ ^ 2), T.inverse_length_volume]
  ring

end QG.Geometry.SpatialSimilarity
