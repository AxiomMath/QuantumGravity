import QG.Geometry.Constraints.Frame

/-! Entrywise derivatives of spinor fields and their frame connection. -/

noncomputable section

open Matrix

namespace QG.Geometry

open ScalarModel

abbrev SpinSmooth (n : ℕ) (ψ : SpinField) : Prop :=
  ∀ r, ContDiff ℝ n (fun x => ψ x r)

theorem SpinSmooth.of_le {m n : ℕ} {ψ : SpinField} (hψ : SpinSmooth n ψ) (hmn : m ≤ n) :
    SpinSmooth m ψ :=
  fun r => (hψ r).of_le (by exact_mod_cast hmn)

theorem MatSmooth.mulVec {n : ℕ} {A : Space3 → EndSpin} {ψ : SpinField}
    (hA : MatSmooth n A) (hψ : SpinSmooth n ψ) :
    SpinSmooth n (fun y => A y *ᵥ ψ y) := by
  intro r
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun s _ => (hA r s).mul (hψ s)

theorem spinD_smooth {n : ℕ} {ψ : SpinField} (hψ : SpinSmooth (n + 1) ψ) (i : Axis) :
    SpinSmooth n (spinD ψ i) :=
  fun r => partialD_smooth (hψ r) i

theorem spinD_add {u w : SpinField} (hu : SpinSmooth 1 u) (hw : SpinSmooth 1 w)
    (i : Axis) (x : Space3) :
    spinD (fun y => u y + w y) i x = spinD u i x + spinD w i x := by
  funext r
  simp only [spinD, Pi.add_apply, partialD,
    fderiv_fun_add ((hu r).differentiable one_ne_zero x) ((hw r).differentiable one_ne_zero x),
    _root_.add_apply]

theorem spinD_mulVec {A : Space3 → EndSpin} {ψ : SpinField} (hA : MatSmooth 1 A)
    (hψ : SpinSmooth 1 ψ) (i : Axis) (x : Space3) :
    spinD (fun y => A y *ᵥ ψ y) i x = matD A i x *ᵥ ψ x + A x *ᵥ spinD ψ i x := by
  funext r
  simp only [spinD, Pi.add_apply, Matrix.mulVec, dotProduct, matD_apply]
  have hd (s : SpinIndex) := (hψ s).differentiable one_ne_zero x
  rw [partialD_sum _ (f := fun s y => A y r s * ψ y s)
    (fun s _ => (hA.differentiable le_rfl r s x).mul (hd s)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [partialD_mul (hA.differentiable le_rfl r s x) (hd s),
    mul_comm (ψ x s), add_comm]

theorem spinD_comm {ψ : SpinField} (hψ : SpinSmooth 2 ψ) (i j : Axis) (x : Space3) :
    spinD (spinD ψ j) i x = spinD (spinD ψ i) j x := by
  funext r
  exact congrFun (partialD_comm (hψ r) j i) x

private theorem partialD_spinDot {u w : SpinField} (hu : SpinSmooth 1 u)
    (hw : SpinSmooth 1 w) (i : Axis) (x : Space3) :
    partialD (fun y => u y ⬝ᵥ w y) i x =
      (spinD u i x ⬝ᵥ w x) + (u x ⬝ᵥ spinD w i x) := by
  simp only [dotProduct, spinD]
  have hd (r : SpinIndex) := (hu r).differentiable one_ne_zero x
  have he (r : SpinIndex) := (hw r).differentiable one_ne_zero x
  rw [partialD_sum _ (f := fun r y => u y r * w y r) (fun r _ => (hd r).mul (he r)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [partialD_mul (hd r) (he r), mul_comm (w x r), add_comm]

theorem partialD_spinPair {u w : SpinField} {A : Space3 → EndSpin}
    (hu : SpinSmooth 1 u) (hA : MatSmooth 1 A) (hw : SpinSmooth 1 w) (i : Axis) (x : Space3) :
    partialD (fun y => spinPair (u y) (A y) (w y)) i x =
      spinPair (spinD u i x) (A x) (w x) + spinPair (u x) (matD A i x) (w x) +
        spinPair (u x) (A x) (spinD w i x) := by
  simp only [spinPair]
  rw [partialD_spinDot hu (hA.mulVec hw), spinD_mulVec hA hw, dotProduct_add]
  abel

theorem spinLift_add (A B : Mat3) : spinLift (A + B) = spinLift A + spinLift B := by
  simp only [spinLift, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

theorem spinLift_sub (A B : Mat3) : spinLift (A - B) = spinLift A - spinLift B := by
  simp only [spinLift, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]

theorem spinLift_apply (A : Mat3) (r s : SpinIndex) :
    spinLift A r s = (1 / 4 : ℝ) * ∑ a, ∑ b, A a b * (pauli a * pauli b) r s := by
  simp only [spinLift, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

theorem MatSmooth.spinLift {n : ℕ} {A : Metric3} (hA : MatSmooth n A) :
    MatSmooth n (fun y => spinLift (A y)) := by
  intro r s
  simp only [spinLift_apply]
  exact contDiff_const.mul (ContDiff.sum fun a _ =>
    ContDiff.sum fun b _ => (hA a b).mul contDiff_const)

theorem matD_spinLift {A : Metric3} (hA : MatSmooth 1 A) (i : Axis) (x : Space3) :
    matD (fun y => spinLift (A y)) i x = spinLift (matD A i x) := by
  ext r s
  simp only [spinLift_apply, matD_apply]
  rw [congrFun (partialD_scale (1 / 4 : ℝ) _ i) x]
  congr 1
  rw [partialD_sum _ (f := fun a y => ∑ b, A y a b * (pauli a * pauli b) r s)
    (fun a _ => DifferentiableAt.fun_sum fun b _ => (hA.differentiable le_rfl a b x).mul_const _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialD_sum _ (f := fun b y => A y a b * (pauli a * pauli b) r s)
    (fun b _ => (hA.differentiable le_rfl a b x).mul_const _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [partialD_mul (hA.differentiable le_rfl a b x) (differentiableAt_const _) i]
  simp [partialD, mul_comm]

theorem matD_skew {A : Space3 → Matrix ι ι ℝ} (hA : ∀ x, (A x)ᵀ = -A x)
    (i : Axis) (x : Space3) : (matD A i x)ᵀ = -matD A i x := by
  rw [← matD_transpose, funext hA]
  ext a b
  change partialD (fun y => -A y a b) i x = -partialD (fun y => A y a b) i x
  simp only [partialD, fderiv_fun_neg, _root_.neg_apply]

theorem curvature_skew {Ω : Axis → Metric3} (hΩ : ∀ i x, (Ω i x)ᵀ = -Ω i x)
    (i j : Axis) (x : Space3) : (curvature Ω i j x)ᵀ = -curvature Ω i j x := by
  simp only [curvature, transpose_add, transpose_sub, transpose_mul, matD_skew (hΩ _),
    hΩ, neg_mul, mul_neg, neg_neg]
  abel

theorem covSpin_smooth {Ω : Axis → Metric3} {ψ : SpinField}
    (hΩ : ∀ i, MatSmooth 1 (Ω i)) (hψ : SpinSmooth 2 ψ) (i : Axis) :
    SpinSmooth 1 (covSpin Ω ψ i) :=
  fun r => (spinD_smooth (n := 1) hψ i r).add
    (((hΩ i).spinLift.mulVec (hψ.of_le (by decide : 1 ≤ 2))) r)

theorem covSpin_comm {Ω : Axis → Metric3} {ψ : SpinField}
    (hΩ : ∀ i, MatSmooth 1 (Ω i)) (hskew : ∀ i x, (Ω i x)ᵀ = -Ω i x)
    (hψ : SpinSmooth 2 ψ) (i j : Axis) (x : Space3) :
    covSpin Ω (covSpin Ω ψ j) i x - covSpin Ω (covSpin Ω ψ i) j x =
      spinLift (curvature Ω i j x) *ᵥ ψ x := by
  have hψ₁ := hψ.of_le (by decide : 1 ≤ 2)
  have hL (k : Axis) := (hΩ k).spinLift
  have expand (k l : Axis) : covSpin Ω (covSpin Ω ψ l) k x =
      spinD (spinD ψ l) k x + (spinLift (matD (Ω l) k x) *ᵥ ψ x) +
        (spinLift (Ω l x) *ᵥ spinD ψ k x) +
        (spinLift (Ω k x) *ᵥ spinD ψ l x) +
        ((spinLift (Ω k x) * spinLift (Ω l x)) *ᵥ ψ x) := by
    change spinD (fun y => spinD ψ l y + spinLift (Ω l y) *ᵥ ψ y) k x +
      spinLift (Ω k x) *ᵥ (spinD ψ l x + spinLift (Ω l x) *ᵥ ψ x) = _
    rw [spinD_add (spinD_smooth (n := 1) hψ l) ((hL l).mulVec hψ₁),
      spinD_mulVec (hL l) hψ₁, matD_spinLift (hΩ l)]
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  rw [expand i j, expand j i, spinD_comm hψ i j, curvature, spinLift_add, spinLift_sub,
    ← spinLift_bracket _ _ (hskew i x) (hskew j x)]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec]
  abel

end QG.Geometry
