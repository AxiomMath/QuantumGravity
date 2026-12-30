import QG.Geometry.Constraints.LocalGenerator

/-! Spatial commutator identities for the shift part of the generator. -/

noncomputable section
open Matrix
namespace QG.Geometry.Hamiltonian
open ScalarModel

/-- Directional differentiation in the spatial chart. -/
def shiftAct (X : Vector3) (f : Function3) : Function3 :=
  fun x => ∑ k, X k x * partialD f k x

/-- Coordinate components of the vector-field Lie bracket. -/
def shiftCommutator (X Z : Vector3) : Vector3 :=
  fun i => shiftAct X (Z i) - shiftAct Z (X i)

theorem shiftAct_smooth {X : Vector3} {f : Function3} (hX : Current X)
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (shiftAct X f) :=
  ContDiff.sum fun k _ => (hX k).mul (partialD_smooth (m := 1) hf k)

theorem shiftCommutator_smooth {X Z : Vector3} (hX : ∀ i, ContDiff ℝ 2 (X i))
    (hZ : ∀ i, ContDiff ℝ 2 (Z i)) : Current (shiftCommutator X Z) :=
  fun i => (shiftAct_smooth (fun j => (hX j).of_le (by decide)) (hZ i)).sub
    (shiftAct_smooth (fun j => (hZ j).of_le (by decide)) (hX i))

theorem shiftCommutator_compact {X Z : Vector3} (hX : ∀ i, HasCompactSupport (X i))
    (i : Axis) : HasCompactSupport (shiftCommutator X Z i) := by
  unfold shiftCommutator
  apply HasCompactSupport.sub
  · change HasCompactSupport (∑ j, fun x => X j x * partialD (Z i) j x)
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun j _ => (hX j).mul_right
  · change HasCompactSupport (∑ j, fun x => Z j x * partialD (X i) j x)
    exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
      HasCompactSupport.zero fun j _ => ((hX i).fderiv_apply ℝ (axis j)).mul_left

private theorem shiftAct_partial {X : Vector3} {f : Function3} (hX : Current X)
    (hf : ContDiff ℝ 2 f) (i : Axis) (x : Space3) :
    partialD (shiftAct X f) i x =
      ∑ k, (X k x * partialD (partialD f k) i x + partialD f k x * partialD (X k) i x) := by
  have hx (k : Axis) := (hX k).differentiable one_ne_zero x
  have hd (k : Axis) := (partialD_smooth (m := 1) hf k).differentiable one_ne_zero x
  unfold shiftAct
  rw [partialD_sum _ (f := fun k y => X k y * partialD f k y)
    (fun k _ => (hx k).mul (hd k))]
  exact Finset.sum_congr rfl fun k _ => partialD_mul (hx k) (hd k) _

theorem shiftAct_commutator {X Z : Vector3} {f : Function3}
    (hX : Current X) (hZ : Current Z) (hf : ContDiff ℝ 2 f) (x : Space3) :
    shiftAct X (shiftAct Z f) x - shiftAct Z (shiftAct X f) x =
      shiftAct (shiftCommutator X Z) f x := by
  have h2 :
      (∑ i, ∑ j, X i x * (Z j x * partialD (partialD f j) i x)) =
      ∑ i, ∑ j, Z i x * (X j x * partialD (partialD f j) i x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [congrFun (partialD_comm hf i j) x]
      ring
  have h1 (A B : Vector3) : (∑ i, ∑ j, A i x * (partialD f j x * partialD (B j) i x)) =
      ∑ j, shiftAct A (B j) x * partialD f j x := by
    rw [Finset.sum_comm]
    simp only [shiftAct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change (∑ i, X i x * partialD (shiftAct Z f) i x) -
    (∑ i, Z i x * partialD (shiftAct X f) i x) = _
  simp only [shiftAct_partial hZ hf, shiftAct_partial hX hf, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib, h2, h1]
  change _ = ∑ i, (shiftAct X (Z i) x - shiftAct Z (X i) x) * partialD f i x
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

private def shiftJac (X : Vector3) : Metric3 :=
  fun x => Matrix.of fun i j => partialD (X j) i x

private def matrixAct (X : Vector3) (h : Metric3) : Metric3 :=
  fun x => Matrix.of fun i j => shiftAct X (fun y => h y i j) x

private theorem jac_smooth {X : Vector3} (hX : ∀ i, ContDiff ℝ 2 (X i)) :
    MatSmooth 1 (shiftJac X) :=
  fun i j => partialD_smooth (m := 1) (hX j) i

private theorem matrixAct_smooth {X : Vector3} {h : Metric3}
    (hX : Current X) (hh : MatSmooth 2 h) : MatSmooth 1 (matrixAct X h) :=
  fun i j => shiftAct_smooth hX (hh i j)

private theorem matrixAct_transpose (X : Vector3) (h : Metric3) (x : Space3) :
    matrixAct X (fun y => (h y)ᵀ) x = (matrixAct X h x)ᵀ := rfl

private theorem matrixAct_commutator {X Z : Vector3} {h : Metric3}
    (hX : Current X) (hZ : Current Z) (hh : MatSmooth 2 h) (x : Space3) :
    matrixAct X (matrixAct Z h) x - matrixAct Z (matrixAct X h) x =
      matrixAct (shiftCommutator X Z) h x := by
  ext i j
  exact shiftAct_commutator hX hZ (hh i j) x

private theorem metricLie_eq (h : Metric3) (X : Vector3) (x : Space3) :
    metricLie h X x = matrixAct X h x + shiftJac X x * h x + h x * (shiftJac X x)ᵀ := by
  ext i j
  simp only [metricLie, lieMetric, matrixAct, shiftAct, shiftJac, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, transpose_apply, Finset.sum_add_distrib, entryD]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem partialD_add_fun {f g : Function3} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Axis) :
    partialD (f + g) i x = partialD f i x + partialD g i x := by
  simp only [partialD, fderiv_add hf hg, _root_.add_apply]

private theorem matrixAct_add (X : Vector3) {h p : Metric3} (hh : MatSmooth 1 h)
    (hp : MatSmooth 1 p) (x : Space3) :
    matrixAct X (h + p) x = matrixAct X h x + matrixAct X p x := by
  ext i j
  change shiftAct X ((fun y => h y i j) + (fun y => p y i j)) x = _
  simp only [shiftAct, matrixAct, Matrix.of_apply, Matrix.add_apply,
    partialD_add_fun (hh.differentiable le_rfl i j x) (hp.differentiable le_rfl i j x),
    mul_add, Finset.sum_add_distrib]

private theorem matrixMul_smooth {h p : Metric3} (hh : MatSmooth 1 h)
    (hp : MatSmooth 1 p) : MatSmooth 1 (fun x => h x * p x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hh i k).mul (hp k j)

private theorem matrixAct_mul (X : Vector3) {h p : Metric3}
    (hh : MatSmooth 1 h) (hp : MatSmooth 1 p) (x : Space3) :
    matrixAct X (fun y => h y * p y) x =
      matrixAct X h x * p x + h x * matrixAct X p x := by
  have hd (i j l : Axis) :
      partialD (fun y => (h y * p y) i j) l x =
        ∑ k, (h x i k * entryD p l k j x + p x k j * entryD h l i k x) := by
    simp only [Matrix.mul_apply]
    have h1 (k : Axis) := hh.differentiable le_rfl i k x
    have h2 (k : Axis) := hp.differentiable le_rfl k j x
    rw [partialD_sum _ (f := fun k y => h y i k * p y k j) (fun k _ => (h1 k).mul (h2 k))]
    exact Finset.sum_congr rfl fun k _ => partialD_mul (h1 k) (h2 k) _
  ext i j
  change (∑ l, X l x * partialD (fun y => (h y * p y) i j) l x) = _
  simp only [hd]
  simp only [matrixAct, shiftAct, Matrix.add_apply, Matrix.mul_apply,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => X a x * (h x i b * entryD p a b j x)),
    Finset.sum_comm (f := fun a b => X a x * (p x b j * entryD h a i b x))]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    unfold entryD
    ring

private theorem shiftJac_commutator {X Z : Vector3}
    (hX : ∀ i, ContDiff ℝ 2 (X i)) (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (x : Space3) :
    shiftJac (shiftCommutator X Z) x =
      matrixAct X (shiftJac Z) x - matrixAct Z (shiftJac X) x +
        shiftJac X x * shiftJac Z x - shiftJac Z x * shiftJac X x := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hz : Current Z := fun i => (hZ i).of_le (by decide)
  have hd (i j : Axis) :
      partialD (shiftCommutator X Z j) i x =
        partialD (shiftAct X (Z j)) i x - partialD (shiftAct Z (X j)) i x := by
    have h1 := (shiftAct_smooth hx (hZ j)).differentiable one_ne_zero x
    have h2 := (shiftAct_smooth hz (hX j)).differentiable one_ne_zero x
    simp only [shiftCommutator, partialD, fderiv_sub h1 h2, _root_.sub_apply]
  ext i j
  simp only [shiftJac, matrixAct, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.of_apply, hd, shiftAct_partial hx (hZ j),
    shiftAct_partial hz (hX j), shiftAct, Finset.sum_add_distrib]
  have hx2 (k : Axis) := congrFun (partialD_comm (hX j) k i) x
  have hz2 (k : Axis) := congrFun (partialD_comm (hZ j) k i) x
  simp_rw [hx2, hz2]
  have he (A B : Vector3) : (∑ k, partialD (A j) k x * partialD (B k) i x) =
      ∑ k, partialD (B k) i x * partialD (A j) k x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he Z X, he X Z]
  ring

theorem metricLie_smooth {h : Metric3} {X : Vector3} (hh : MatSmooth 2 h)
    (hX : ∀ i, ContDiff ℝ 2 (X i)) : MatSmooth 1 (metricLie h X) := by
  intro i j
  simp only [metricLie, Matrix.of_apply, lieMetric, entryD]
  exact ContDiff.sum fun k _ =>
    ((((hX k).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).mul
      (partialD_smooth (m := 1) (hh i j) k)).add
      (((hh k j).of_le (by decide)).mul (partialD_smooth (m := 1) (hX k) i))).add
      (((hh i k).of_le (by decide)).mul (partialD_smooth (m := 1) (hX k) j))

private theorem matrixAct_metricLie {h : Metric3} (hh : MatSmooth 2 h)
    {X Z : Vector3} (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (x : Space3) :
    matrixAct X (metricLie h Z) x =
      matrixAct X (matrixAct Z h) x +
        (matrixAct X (shiftJac Z) x * h x + shiftJac Z x * matrixAct X h x) +
        (matrixAct X h x * (shiftJac Z x)ᵀ + h x * (matrixAct X (shiftJac Z) x)ᵀ) := by
  let J := shiftJac Z
  let A := matrixAct Z h
  let B : Metric3 := fun y => J y * h y
  let C : Metric3 := fun y => h y * (J y)ᵀ
  have hJ : MatSmooth 1 J := jac_smooth hZ
  have hJT : MatSmooth 1 (fun y => (J y)ᵀ) := fun i j => hJ j i
  have hA : MatSmooth 1 A := matrixAct_smooth (fun i => (hZ i).of_le (by decide)) hh
  have h₁ := hh.of_le (m := 1) (by decide)
  have hB : MatSmooth 1 B := matrixMul_smooth hJ h₁
  have hC : MatSmooth 1 C := matrixMul_smooth h₁ hJT
  have hAB : MatSmooth 1 (A + B) := fun i j => (hA i j).add (hB i j)
  have hL : metricLie h Z = A + B + C := funext (metricLie_eq h Z)
  rw [hL, matrixAct_add X hAB hC, matrixAct_add X hA hB]
  rw [show matrixAct X B x = _ from matrixAct_mul X hJ h₁ x,
    show matrixAct X C x = _ from matrixAct_mul X h₁ hJT x, matrixAct_transpose]

/-- The commutator of metric Lie derivatives is the Lie derivative in
the vector-field bracket. -/
theorem metricLie_commutator {h : Metric3} {X Z : Vector3} (hh : MatSmooth 2 h)
    (hX : ∀ i, ContDiff ℝ 2 (X i)) (hZ : ∀ i, ContDiff ℝ 2 (Z i)) (x : Space3) :
    metricLie (metricLie h Z) X x - metricLie (metricLie h X) Z x =
      metricLie h (shiftCommutator X Z) x := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hz : Current Z := fun i => (hZ i).of_le (by decide)
  simp only [metricLie_eq, matrixAct_metricLie hh hX, matrixAct_metricLie hh hZ]
  rw [← matrixAct_commutator hx hz hh, shiftJac_commutator hX hZ]
  simp only [transpose_sub, transpose_add, transpose_mul]
  noncomm_ring

end QG.Geometry.Hamiltonian
