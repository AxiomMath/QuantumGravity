import QG.Scalar.Geometry.Dirichlet.EllipticTestAux

/-! Moving the ordered flat derivatives to the elliptic test preserves all
scalar and longitudinal entries of the canonical flat pairing. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

private def ellipticLinear : Test →ₗ[ℝ] Test :=
  LinearMap.id - testLap.toLinearMap + testLap.toLinearMap.comp testLap.toLinearMap

private theorem testD_elliptic (i : Axis) (f : Test) :
    testD i (ellipticLinear f) = ellipticLinear (testD i f) := by
  have h (g : Test) : testD i (testLap g) = testLap (testD i g) :=
    testLap_commutes [i] g
  change testD i (ellipticTest f) = ellipticTest (testD i f)
  simp only [ellipticTest, map_add, map_sub, h]

private def scalarEntries (f : Test) : TensorTest :=
  fun i j => if j = 0 then testD i f else 0

private theorem scalarEntries_map (L : Test →ₗ[ℝ] Test)
    (h : ∀ i f, testD i (L f) = L (testD i f)) (f : Test) (i j : Axis) :
    scalarEntries (L f) i j = L (scalarEntries f i j) := by
  by_cases hj : j = 0 <;> simp [scalarEntries, hj, h]

private theorem scalarGradient_tensorL2 (f : Test) :
    scalarGradient f = tensorL2 (scalarEntries f) := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  change scalarL2 ((if j = 0 then testD i else 0) f) = scalarL2 (scalarEntries f i j)
  by_cases hj : j = 0 <;> simp [scalarEntries, hj]

private def longitudinalEntries (Y : Axis → Test) : TensorTest :=
  fun i j => testD i (Y j) + testD j (Y i) - (2 / 3 * kr i j) • ∑ k, testD k (Y k)

private theorem longitudinalEntries_map (L : Test →ₗ[ℝ] Test)
    (h : ∀ i f, testD i (L f) = L (testD i f)) (Y : Axis → Test) (i j : Axis) :
    longitudinalEntries (fun k => L (Y k)) i j = L (longitudinalEntries Y i j) := by
  simp only [longitudinalEntries, h, map_add, map_sub, map_smul, map_sum]

private theorem longGradient_tensorL2 (Y : Axis → Test) :
    longGradient Y = tensorL2 (longitudinalEntries Y) := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  simp only [longGradient, ContinuousLinearMap.comp_apply, longitudinalL2_apply,
    vectorGradient_apply, tensorL2_apply, longitudinalEntries,
    map_sub, map_add, map_smul, map_sum]

private theorem tensorL2_pairing_elliptic (p q : TensorTest) :
    ⟪tensorL2 p, tensorL2 (fun i j => ellipticTest (q i j))⟫_ℝ =
      ∑ a : Orders 2, ⟪tensorL2 (fun i j => testDerivatives (List.ofFn a.2) (p i j)),
        tensorL2 (fun i j => testDerivatives (List.ofFn a.2) (q i j))⟫_ℝ := by
  simp only [PiLp.inner_apply]
  change (∑ ij : Axis × Axis, ⟪scalarL2 (p ij.1 ij.2),
    scalarL2 (ellipticTest (q ij.1 ij.2))⟫_ℝ) =
      ∑ a : Orders 2, ∑ ij : Axis × Axis,
        ⟪scalarL2 (testDerivatives (List.ofFn a.2) (p ij.1 ij.2)),
          scalarL2 (testDerivatives (List.ofFn a.2) (q ij.1 ij.2))⟫_ℝ
  simp_rw [← ellipticTest_pairing]
  exact Finset.sum_comm

private theorem scalar_pairing_elliptic (f g : Test) :
    ⟪scalarGradient f, scalarGradient (ellipticTest g)⟫_ℝ =
      ∑ a : Orders 2, ⟪scalarGradient (testDerivatives (List.ofFn a.2) f),
        scalarGradient (testDerivatives (List.ofFn a.2) g)⟫_ℝ := by
  simp only [scalarGradient_tensorL2]
  have hE (i j : Axis) : scalarEntries (ellipticTest g) i j =
      ellipticTest (scalarEntries g i j) :=
    scalarEntries_map ellipticLinear testD_elliptic g i j
  have hD (l : List Axis) (p : Test) (i j : Axis) :
      scalarEntries (testDerivatives l p) i j = testDerivatives l (scalarEntries p i j) :=
    scalarEntries_map (testDerivatives l).toLinearMap (fun i p => (testD_commutes i l p).symm) p i j
  simp_rw [show scalarEntries (ellipticTest g) = _ from funext fun i => funext (hE i)]
  rw [tensorL2_pairing_elliptic]
  apply Finset.sum_congr rfl
  intro a _
  rw [show scalarEntries (testDerivatives (List.ofFn a.2) f) = _ from
    funext fun i => funext (hD _ f i), show scalarEntries (testDerivatives (List.ofFn a.2) g) = _ from
    funext fun i => funext (hD _ g i)]

private theorem longitudinal_pairing_elliptic (Y V : Axis → Test) :
    ⟪longGradient Y, longGradient (fun i => ellipticTest (V i))⟫_ℝ =
      ∑ a : Orders 2, ⟪longGradient (vectorTestD (List.ofFn a.2) Y),
        longGradient (vectorTestD (List.ofFn a.2) V)⟫_ℝ := by
  simp only [longGradient_tensorL2]
  have hE : longitudinalEntries (fun k => ellipticTest (V k)) =
      fun i j => ellipticTest (longitudinalEntries V i j) :=
    funext fun i => funext (longitudinalEntries_map ellipticLinear testD_elliptic V i)
  have hD (l : List Axis) (U : Axis → Test) : longitudinalEntries (vectorTestD l U) =
      fun i j => testDerivatives l (longitudinalEntries U i j) :=
    funext fun i => funext (longitudinalEntries_map (testDerivatives l).toLinearMap
      (fun k p => (testD_commutes k l p).symm) U i)
  simp_rw [hE, tensorL2_pairing_elliptic, hD]

/-- Apply the elliptic test to the second argument of the flat form,
equivalently pairing the two ordered differentiated tests. -/
theorem hilbertForm_elliptic (c : Constants) (a b : TestAux) :
    hilbertForm c a (ellipticAux b) = ∑ i : Orders 2,
      hilbertForm c (differentiate (List.ofFn i.2) a) (differentiate (List.ofFn i.2) b) := by
  simp only [hilbertForm, ellipticAux, differentiate_apply, scalar_pairing_elliptic,
    longitudinal_pairing_elliptic, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

end QG.Scalar.Geometry.Dirichlet
