import QG.Scalar.Geometry.Dirichlet.StrongSlot
import QG.Scalar.Geometry.Dirichlet.EllipticTestPairing

/-! The unweighted H² completion for the momentum and spatial rate variables.
Every first derivative of a B₂ potential takes values in this space. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel QG.Approximation

set_option synthInstance.maxSize 2048

abbrev RateJets := PiLp 2 (fun _ : Orders 2 => RealL2)

def rateJets : Test →L[ℝ] RateJets :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a => scalarL2 ∘L testDerivatives (List.ofFn a.2)

def rateSpace : Submodule ℝ RateJets := (LinearMap.range rateJets.toLinearMap).topologicalClosure

abbrev Rate := ↥rateSpace

instance rateComplete : CompleteSpace Rate :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def includeRate : Test →L[ℝ] Rate :=
  rateJets.codRestrict _ fun f => Submodule.le_topologicalClosure _ ⟨f, rfl⟩

theorem dense_rate : DenseRange includeRate := by
  intro y
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact y.property

def rateDerivativeL2 (a : List Axis) (ha : a.length ≤ 2) : Rate →L[ℝ] RealL2 :=
  PiLp.proj 2 (fun _ : Orders 2 => RealL2) (𝕜 := ℝ) ⟨⟨a.length, by omega⟩, a.get⟩ ∘L
    rateSpace.subtypeL

theorem rateDerivativeL2_test (a : List Axis) (ha : a.length ≤ 2) (f : Test) :
    rateDerivativeL2 a ha (includeRate f) = scalarL2 (testDerivatives a f) := by
  change scalarL2 (testDerivatives (List.ofFn a.get) f) = _
  rw [List.ofFn_get]

theorem rateDerivativeL2_test_ae (a : List Axis) (ha : a.length ≤ 2) (f : Test) :
    ⇑(rateDerivativeL2 a ha (includeRate f)) =ᵐ[volume] spatialDerivative f a := by
  rw [rateDerivativeL2_test, ← testDerivatives_apply]
  exact (testDerivatives a f).coeFn_toLp 2 volume

theorem rateDerivativeL2_bound (a : List Axis) (ha : a.length ≤ 2) (u : Rate) :
    ‖rateDerivativeL2 a ha u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val ⟨⟨a.length, by omega⟩, a.get⟩

/-- No derivative of the test on the right needs to be recovered from a
strong representative. All derivatives can instead be transferred to g. -/
theorem ratePair_test (u : Rate) (g : Test) :
    ⟪u, includeRate g⟫_ℝ = ⟪rateDerivativeL2 [] (by simp) u, scalarL2 (ellipticTest g)⟫_ℝ := by
  suffices (fun v : Rate => ⟪v, includeRate g⟫_ℝ) =
      fun v => ⟪rateDerivativeL2 [] (by simp) v, scalarL2 (ellipticTest g)⟫_ℝ from congrFun this u
  apply dense_rate.equalizer (by fun_prop) (by fun_prop)
  funext f
  change ⟪rateJets f, rateJets g⟫_ℝ = ⟪rateDerivativeL2 [] _ (includeRate f), _⟫_ℝ
  rw [PiLp.inner_apply, rateDerivativeL2_test]
  exact ellipticTest_pairing f g

theorem rate_ext {u v : Rate}
    (h : rateDerivativeL2 [] (by simp) u = rateDerivativeL2 [] (by simp) v) : u = v := by
  have he : (fun w => ⟪u, w⟫_ℝ) = fun w => ⟪v, w⟫_ℝ := by
    apply dense_rate.equalizer (by fun_prop) (by fun_prop)
    funext f
    exact (ratePair_test u f).trans (by rw [h, ← ratePair_test]; rfl)
  have hn : ⟪u - v, u - v⟫_ℝ = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (congrFun he _)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)

private def gradientJets (i : Axis) : ScalarCompletion 2 →L[ℝ] RateJets :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a => scalarDerivativeL2 (List.ofFn a.2 ++ [i])
      (by simp) (by simp)

private theorem gradientJets_test (i : Axis) (f : Test) :
    gradientJets i (includeScalar 2 f) = rateJets (testD i f) := by
  apply PiLp.ext
  intro a
  change scalarDerivativeL2 (List.ofFn a.2 ++ [i]) (by simp) (by simp) (includeScalar 2 f) =
    scalarL2 (testDerivatives (List.ofFn a.2) (testD i f))
  rw [scalarDerivativeL2_test, testDerivatives_append]
  rfl

def gradientRate (i : Axis) : ScalarCompletion 2 →L[ℝ] Rate :=
  (gradientJets i).codRestrict _ fun u => by
    have hc : IsClosed (gradientJets i ⁻¹' (rateSpace : Set RateJets)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (gradientJets i).continuous
    apply closure_minimal _ hc (dense_scalar 2 u)
    rintro _ ⟨f, rfl⟩
    change gradientJets i (includeScalar 2 f) ∈ rateSpace
    rw [gradientJets_test]
    exact (includeRate (testD i f)).property

theorem gradientRate_test (i : Axis) (f : Test) :
    gradientRate i (includeScalar 2 f) = includeRate (testD i f) :=
  Subtype.ext (gradientJets_test i f)

theorem gradientRate_derivative (i : Axis) (a : List Axis) (ha : a.length ≤ 2)
    (u : ScalarCompletion 2) : rateDerivativeL2 a ha (gradientRate i u) =
      scalarDerivativeL2 (a ++ [i]) (by simp) (by simp; omega) u := by
  change scalarDerivativeL2 (List.ofFn a.get ++ [i]) (by simp) (by simp; omega) u = _
  congr 2
  simp only [List.ofFn_get]

end QG.Scalar.Geometry.Dirichlet
