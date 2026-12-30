import QG.Geometry.Hamiltonian.FreeNorm
import QG.Geometry.Hamiltonian.CurvatureBulk

/-! The Euclidean connection bulk term in the transverse-traceless plus trace gauge. -/

noncomputable section

open MeasureTheory Matrix

namespace QG.Geometry

open ScalarModel

/-- The crossed first-derivative contraction of a transverse-traceless tensor. -/
def tensorCrossGradient (q : TT) (x : Space3) : ℝ :=
  ∑ i, ∑ j, ∑ k, partialD (q.val i j) k x * partialD (q.val i k) j x

private theorem rotate_three (f : Axis → Axis → Axis → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := calc
  _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
  _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem kr_contract (i : Axis) (f : Axis → ℝ) :
    (∑ j, kr i j * f j) = f i := by
  simp [kr, ite_mul]

private def derivativeSquare (A : Axis → Axis → Axis → ℝ) : ℝ :=
  ∑ i, ∑ k, ∑ l, (A i k l) ^ 2

private def derivativeCross (A : Axis → Axis → Axis → ℝ) : ℝ :=
  ∑ i, ∑ k, ∑ l, A l i k * A k i l

private theorem connBulk_one (A : Axis → Axis → Axis → ℝ)
    (hs : ∀ i j k, A i j k = A i k j) :
    connBulk 1 (fun a i j => (A i a j + A j a i - A a i j) / 2) =
      -derivativeSquare A / 4 + derivativeCross A / 2 -
        ∑ l, ((∑ k, A l k k) / 2) * ((∑ i, A i i l) - (∑ i, A l i i) / 2) := by
  let G (a i j : Axis) := (A i a j + A j a i - A a i j) / 2
  change connBulk 1 G = _
  have hdiag (i : Axis) :
      (∑ j, (1 : Mat3) i j * ∑ k, ∑ l, (G k j l * G l i k - G k k l * G l i j)) =
        ∑ k, ∑ l, (G k i l * G l i k - G k k l * G l i i) := by
    simpa only [Matrix.one_apply, kr] using
      kr_contract i (fun j => ∑ k, ∑ l, (G k j l * G l i k - G k k l * G l i j))
  have hterm (i k l : Axis) :
      G k i l * G l i k =
        (A i k l) ^ 2 / 4 - (A l i k) ^ 2 / 4 - (A k i l) ^ 2 / 4 +
          A l i k * A k i l / 2 := by
    dsimp only [G]
    rw [hs i l k, hs l k i, hs k l i]
    ring
  have hfirst : (∑ i, ∑ k, ∑ l, G k i l * G l i k) =
      -derivativeSquare A / 4 + derivativeCross A / 2 := by
    have hcycle : (∑ i, ∑ k, ∑ l, (A l i k) ^ 2) = derivativeSquare A :=
      (rotate_three (fun l i k => (A l i k) ^ 2)).symm
    have hswap : (∑ i, ∑ k, ∑ l, (A k i l) ^ 2) = derivativeSquare A := Finset.sum_comm
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      hcycle, hswap, derivativeCross]
    unfold derivativeSquare
    ring
  have hleft (l : Axis) : (∑ k, G k k l) = (∑ k, A l k k) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [G]; ring
  have hright (l : Axis) : (∑ i, G l i i) = (∑ i, A i i l) - (∑ i, A l i i) / 2 := by
    have term (i : Axis) : G l i i = A i i l - A l i i / 2 := by
      dsimp only [G]
      rw [hs i l i]
      ring
    simp only [term, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hsecond :
      (∑ i, ∑ k, ∑ l, G k k l * G l i i) =
        ∑ l, ((∑ k, A l k k) / 2) * ((∑ i, A i i l) - (∑ i, A l i i) / 2) := calc
    _ = ∑ l, ∑ i, ∑ k, G k k l * G l i i :=
      (rotate_three (fun l i k => G k k l * G l i i)).symm
    _ = ∑ l, (∑ k, G k k l) * (∑ i, G l i i) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by simp only [hleft, hright]
  simp only [connBulk, hdiag]
  simp only [Finset.sum_sub_distrib, hfirst, hsecond]

private def addTrace (r : ℝ) (A : Axis → Axis → Axis → ℝ) (u : Axis → ℝ)
    (i j k : Axis) : ℝ :=
  r * A i j k + u i * kr j k

private theorem derivativeSquare_addTrace (r : ℝ) (A : Axis → Axis → Axis → ℝ)
    (u : Axis → ℝ) (hA : ∀ i, (∑ j, A i j j) = 0) :
    derivativeSquare (addTrace r A u) = r ^ 2 * derivativeSquare A + 3 * ∑ i, (u i) ^ 2 := by
  have hterm (i j k : Axis) : (addTrace r A u i j k) ^ 2 =
      r ^ 2 * (A i j k) ^ 2 + kr j k * (2 * r * u i * A i j k + (u i) ^ 2) := by
    by_cases h : j = k <;> simp [addTrace, kr, h] <;> ring
  have hrow (i : Axis) :
      (∑ j, (2 * r * u i * A i j j + (u i) ^ 2)) = 3 * (u i) ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hA, mul_zero, zero_add]
    norm_num [Axis, nsmul_eq_mul]
  simp only [derivativeSquare, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, kr_contract, hrow]

private theorem derivativeCross_addTrace (r : ℝ) (A : Axis → Axis → Axis → ℝ)
    (u : Axis → ℝ) (hA : ∀ i, (∑ j, A j j i) = 0) :
    derivativeCross (addTrace r A u) = r ^ 2 * derivativeCross A + ∑ i, (u i) ^ 2 := by
  have hterm (i k l : Axis) : addTrace r A u l i k * addTrace r A u k i l =
      r ^ 2 * (A l i k * A k i l) + kr i l * (r * A l i k * u k) +
        kr i k * (r * u l * A k i l) + kr i k * (kr i l * (u l * u k)) := by
    dsimp only [addTrace]
    ring
  have hmix :
      (∑ i, ∑ k, ∑ l, kr i l * (r * A l i k * u k)) = 0 := calc
    _ = ∑ i, ∑ k, r * A i i k * u k := by simp only [kr_contract]
    _ = ∑ k, ∑ i, r * A i i k * u k := Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hA, mul_zero, zero_mul,
      Finset.sum_const_zero]
  have hmix' : (∑ i, ∑ k, ∑ l, kr i k * (r * u l * A k i l)) = 0 := calc
    _ = ∑ i, ∑ l, ∑ k, kr i k * (r * u l * A k i l) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, kr i l * (r * A l i k * u k) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := hmix
  simp only [derivativeCross, hterm, Finset.sum_add_distrib, hmix, hmix', add_zero]
  simp only [← Finset.mul_sum, kr_contract, pow_two]

private theorem connBulk_addTrace (r : ℝ) (A : Axis → Axis → Axis → ℝ) (u : Axis → ℝ)
    (hs : ∀ i j k, A i j k = A i k j) (ht : ∀ i, (∑ j, A i j j) = 0)
    (hd : ∀ i, (∑ j, A j j i) = 0) :
    connBulk 1 (fun a i j =>
      (addTrace r A u i a j + addTrace r A u j a i - addTrace r A u a i j) / 2) =
        -(r ^ 2 / 4) * derivativeSquare A + (r ^ 2 / 2) * derivativeCross A +
          (∑ i, (u i) ^ 2) / 2 := by
  have hsym (i j k : Axis) : addTrace r A u i j k = addTrace r A u i k j := by
    rw [addTrace, addTrace, hs i j k, kr_symm j k]
  have htrace (i : Axis) : (∑ j, addTrace r A u i j j) = 3 * u i := by
    simp only [addTrace, kr, ite_true, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      ht, mul_zero, zero_add]
    norm_num [Axis, nsmul_eq_mul]
  have hdiv (i : Axis) : (∑ j, addTrace r A u j j i) = u i := by
    have he (j : Axis) : u j * kr j i = kr i j * u j := by rw [kr_symm j i, mul_comm]
    simp only [addTrace, Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, zero_add,
      he, kr_contract]
  have htail (i : Axis) : (3 * u i / 2) * (u i - 3 * u i / 2) = -(3 / 4 : ℝ) * (u i) ^ 2 := by
    ring
  rw [connBulk_one _ hsym, derivativeSquare_addTrace r A u ht, derivativeCross_addTrace r A u hd]
  simp only [htrace, hdiv, htail, ← Finset.mul_sum]
  ring

theorem flatBulk_pointwise (c : Constants) (z : Label) (p : Potentials) (x : Space3)
    (hu : DifferentiableAt ℝ p.u x) :
    connBulk 1 (fun a i j => flatGamma (metric c z p) a i j x) =
      -(c.kappa ^ 2 / 4) * tensorGradient z.1.1 x +
        (c.kappa ^ 2 / 2) * tensorCrossGradient z.1.1 x + gradientSquare p.u x / 2 := by
  let q := z.1.1
  let A (i j k : Axis) := partialD (q.val j k) i x
  have hs (i j k : Axis) : A i j k = A i k j := by
    dsimp only [A]
    rw [(tt_spec q).1 j k]
  have ht (i : Axis) : (∑ j, A i j j) = 0 := by
    dsimp only [A]
    rw [← partialD_sum _ (f := fun j y => q.val j j y)
      (fun j _ => SchwartzMap.differentiableAt _),
      show (fun y => ∑ j, q.val j j y) = (fun _ => 0) from funext (tt_spec q).2.1]
    simp [partialD]
  have hd (i : Axis) : (∑ j, A j j i) = 0 := (tt_spec q).2.2 i x
  have hgamma (a i j : Axis) :
      flatGamma (metric c z p) a i j x =
        (addTrace c.kappa A (fun k => partialD p.u k x) i a j +
          addTrace c.kappa A (fun k => partialD p.u k x) j a i -
          addTrace c.kappa A (fun k => partialD p.u k x) a i j) / 2 := by
    simp only [flatGamma, entryD, metric_partial c z p x hu, addTrace, A, q]
    ring
  have hnorm : derivativeSquare A = tensorGradient q x :=
    rotate_three (fun i j k => (A i j k) ^ 2)
  simp only [hgamma, connBulk_addTrace c.kappa A _ hs ht hd, hnorm]
  rfl

theorem tensorCrossGradient_integrable (q : TT) : Integrable (tensorCrossGradient q) := by
  change Integrable (fun x => ∑ i, ∑ j, ∑ k, testD k (q.val i j) x * testD j (q.val i k) x)
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => test_product ((testD k (q.val i j)).memLp 4) (testD j (q.val i k))

theorem tensorCrossGradient_integral (q : TT) : (∫ x, tensorCrossGradient q x) = 0 := by
  have horder (x : Space3) : tensorCrossGradient q x =
      ∑ i, ∑ k, ∑ j, testD k (q.val i j) x * testD j (q.val i k) x :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [horder]
  have hint (i k j : Axis) := test_product ((testD k (q.val i j)).memLp 4) (testD j (q.val i k))
  have hb (i k j : Axis) :=
    test_product ((testD k (testD j (q.val i j))).memLp 4) (q.val i k)
  have hsum (i k : Axis) := integrable_finsetSum Finset.univ fun j _ => hint i k j
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hsum i k)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => hsum i k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  have ibp (j : Axis) :
      (∫ x, testD k (q.val i j) x * testD j (q.val i k) x) =
        -(∫ x, testD k (testD j (q.val i j)) x * q.val i k x) := by
    rw [testD_comm (q.val i j) k j]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := ⇑(testD k (q.val i j))) (g := ⇑(q.val i k)) (v := axis j)
      (by
        change Integrable (fun x => testD j (testD k (q.val i j)) x * q.val i k x)
        rw [← testD_comm (q.val i j) k j]
        exact hb i k j)
      (hint i k j)
      (test_product ((testD k (q.val i j)).memLp 4) (q.val i k))
      (fun _ _ => SchwartzMap.differentiableAt _) (fun _ _ => SchwartzMap.differentiableAt _)
  have hdiv : (∑ j, testD j (q.val i j)) = 0 := by
    simpa only [(tt_spec q).1 i] using tt_div q i
  rw [integral_finsetSum _ (fun j _ => hint i k j)]
  simp_rw [ibp, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hb i k j),
    ← Finset.sum_mul, ← _root_.sum_apply, ← map_sum, hdiv, map_zero]
  simp

theorem flatBulk_integral (c : Constants) (z : Label) (p : Potentials) (hp : PotentialEnd p) :
    let h := metric c z p
    let f (x : Space3) := connBulk 1 (fun a i j => flatGamma h a i j x)
    Integrable f ∧ (∫ x, f x) =
      -(c.kappa ^ 2 / 4) * (∫ x, tensorGradient z.1.1 x) + (∫ x, gradientSquare p.u x) / 2 := by
  dsimp only
  have ht := tensorGradient_integrable z.1.1
  have hc := tensorCrossGradient_integrable z.1.1
  have hu := hp.scalar.gradient_decay.integrable (by decide)
  have he (x : Space3) := flatBulk_pointwise c z p x (hp.scalar.smooth.differentiable (by simp) x)
  have h₁ : Integrable (fun x => -(c.kappa ^ 2 / 4) * tensorGradient z.1.1 x) := ht.const_mul _
  have h₂ : Integrable (fun x => (c.kappa ^ 2 / 2) * tensorCrossGradient z.1.1 x) := hc.const_mul _
  have h₃ : Integrable (fun x => gradientSquare p.u x / 2) := hu.div_const _
  simp_rw [he]
  refine ⟨(h₁.fun_add h₂).fun_add h₃, ?_⟩
  rw [integral_add (h₁.fun_add h₂) h₃, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    tensorCrossGradient_integral, integral_div, mul_zero, add_zero]

end QG.Geometry
