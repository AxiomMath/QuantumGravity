import QG.Scalar.Geometry.Dirichlet.SpatialTT
import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Scalar.Geometry.Dirichlet.EllipticTestFourier
import QG.Scalar.Geometry.Dirichlet.ScalarApprox
import QG.Geometry.Hamiltonian.TTLongitudinal

/-! Recover the strong vector potential of a longitudinal H² tensor. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem rate_of_smooth (f : Function3) (hf : ∀ s : ℕ, ContDiff ℝ s f)
    (h : ∀ a : List Axis, a.length ≤ 2 → MemLp (spatialDerivative f a) 2 volume) :
    ∃ v : Rate, ⇑(rateValue v) =ᵐ[volume] f := by
  obtain ⟨g, hg, _⟩ := exists_l2_cutoff 2 f hf h
  let J : RateJets := WithLp.toLp 2 fun a : Orders 2 =>
    (h (List.ofFn a.2) (by simp; omega)).toLp (spatialDerivative f (List.ofFn a.2))
  have hj : Tendsto (fun n => rateJets (g n)) atTop (𝓝 J) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders 2 => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    exact tendsto_cutoffDerivative (h (List.ofFn a.2) (by simp; omega))
      (hg (List.ofFn a.2) (by simp; omega))
  have hm : J ∈ rateSpace := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hj
    (Eventually.of_forall fun n => (includeRate (g n)).property)
  refine ⟨⟨J, hm⟩, ?_⟩
  exact (h [] (by simp)).coeFn_toLp

private def tensorRates (T : Axis → Axis → Rate) : Jets 2 :=
  WithLp.toLp 2 fun a : Orders 2 => WithLp.toLp 2 fun ij : Axis × Axis => (T ij.1 ij.2).val a

private def zeroOrder : Orders 2 := ⟨⟨([] : List Axis).length, by simp⟩, ([] : List Axis).get⟩

private theorem tensorRates_zero (T : Axis → Axis → Rate) (i j : Axis) :
    tensorRates T zeroOrder (i,j) = rateValue (T i j) := rfl

private def vectorRate (U : VectorField 2) (i j : Axis) : Rate :=
  gradientRate i (vectorComponent j U) + gradientRate j (vectorComponent i U) -
    (2 / 3 * kr i j) • ∑ k : Axis, gradientRate k (vectorComponent k U)

private def longTest (Y : Axis → Test) (i j : Axis) : Test :=
  testD i (Y j) + testD j (Y i) - (2 / 3 * kr i j) • ∑ k : Axis, testD k (Y k)

private theorem vectorRate_test (Y : Axis → Test) (i j : Axis) :
    vectorRate (includeVector 2 Y) i j = includeRate (longTest Y i j) := by
  simp only [vectorRate, vectorComponent_test, gradientRate_test, longTest, map_add, map_sub,
    map_smul, map_sum]

private theorem vectorJets_entry (Y : Axis → Test) (a : Orders 2) (i j : Axis) :
    vectorJets 2 Y a (i,j) = scalarL2 (testDerivatives (List.ofFn a.2) (longTest Y i j)) := by
  rw [vectorJets_apply]
  simp only [longGradient, ContinuousLinearMap.comp_apply, longitudinalL2_apply,
    vectorGradient_apply, longTest, map_add, map_sub, map_smul, map_sum]
  simp only [vectorTestD, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, testD_commutes]

private theorem tensorRates_vectorRate (U : VectorField 2) : tensorRates (vectorRate U) = U.val := by
  refine (dense_vector 2).induction_on U (isClosed_eq ?_ continuous_subtype_val) ?_
  · apply (PiLp.continuous_toLp 2 (fun _ : Orders 2 => TensorL2)).comp
    apply continuous_pi
    intro a
    apply (PiLp.continuous_toLp 2 (fun _ : Axis × Axis => RealL2)).comp
    apply continuous_pi
    rintro ⟨i,j⟩
    change Continuous (fun U : VectorField 2 => (vectorRate U i j).val a)
    unfold vectorRate
    fun_prop
  · intro Y
    apply PiLp.ext
    intro a
    apply PiLp.ext
    rintro ⟨i,j⟩
    change (vectorRate (includeVector 2 Y) i j).val a = vectorJets 2 Y a (i,j)
    rw [vectorRate_test, vectorJets_entry]
    rfl

private theorem elliptic_longTest (Y : Axis → Test) (i j : Axis) :
    ellipticTest (longTest Y i j) = longTest (fun k => ellipticTest (Y k)) i j := by
  let E : Test →ₗ[ℝ] Test := LinearMap.id - testLap.toLinearMap + testLap.toLinearMap.comp testLap.toLinearMap
  have hE (f : Test) : E f = ellipticTest f := rfl
  have hD (k : Axis) (f : Test) : E (testD k f) = testD k (E f) := by
    simp only [hE, ellipticTest, map_add, map_sub]
    rw [show testD k (testLap f) = testLap (testD k f) from testLap_commutes [k] f,
      show testD k (testLap (testLap f)) = testLap (testD k (testLap f)) from
        testLap_commutes [k] (testLap f),
      show testD k (testLap f) = testLap (testD k f) from testLap_commutes [k] f]
  change E (longTest Y i j) = _
  calc
    _ = longTest (fun k => E (Y k)) i j := by
      simp only [longTest, map_add, map_sub, map_smul, map_sum, hD]
    _ = _ := by simp only [hE]

private theorem tensorRates_pair (T : Axis → Axis → Rate) (Y : Axis → Test) :
    ⟪tensorRates T, vectorJets 2 Y⟫_ℝ =
      ⟪tensorRates T zeroOrder, longGradient (fun k => ellipticTest (Y k))⟫_ℝ := by
  simp only [PiLp.inner_apply]
  change (∑ a : Orders 2, ∑ ij : Axis × Axis,
    ⟪(T ij.1 ij.2).val a, vectorJets 2 Y a ij⟫_ℝ) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  simp_rw [vectorJets_entry]
  change ⟪T i j, includeRate (longTest Y i j)⟫_ℝ = _
  rw [ratePair_test, elliptic_longTest]
  have hL := vectorJets_entry (fun k => ellipticTest (Y k)) zeroOrder i j
  change longGradient (fun k => ellipticTest (Y k)) (i,j) =
    scalarL2 (longTest (fun k => ellipticTest (Y k)) i j) at hL
  change ⟪rateValue (T i j), _⟫_ℝ =
    ⟪rateValue (T i j), longGradient (fun k => ellipticTest (Y k)) (i,j)⟫_ℝ
  rw [hL]

private theorem zeroOrder_mem (U : VectorField 2) : U.val zeroOrder ∈ longitudinalSpace := by
  refine (dense_vector 2).induction_on U ?_ ?_
  · exact longitudinalSpace_closed.preimage
      ((PiLp.continuous_apply 2 (fun _ : Orders 2 => TensorL2) zeroOrder).comp continuous_subtype_val)
  · intro Y
    exact ⟨⟨vectorGradient Y, vectorGradient_mem Y⟩, rfl⟩

private theorem projection_zeroOrder (T : Axis → Axis → Rate)
    (hT : tensorRates T zeroOrder ∈ longitudinalSpace) :
    ∃ U : VectorField 2, U.val zeroOrder = tensorRates T zeroOrder := by
  let J := tensorRates T
  let U : VectorField 2 := (vectorSpace 2).orthogonalProjectionOnto J
  let D := J zeroOrder - U.val zeroOrder
  have hD : D ∈ longitudinalSpace := longitudinalSpace.sub_mem hT (zeroOrder_mem U)
  have hTest (Y : Axis → Test) : ⟪D, longGradient Y⟫_ℝ = 0 := by
    choose V hV using fun k => ellipticTest_surjective (Y k)
    change ⟪J zeroOrder - U.val zeroOrder, longGradient Y⟫_ℝ = 0
    rw [← funext hV, inner_sub_left]
    have h₁ := tensorRates_pair T V
    have h₂ := tensorRates_pair (vectorRate U) V
    rw [tensorRates_vectorRate] at h₂
    change ⟪J, vectorJets 2 V⟫_ℝ = _ at h₁
    rw [← h₁, ← h₂, ← inner_sub_left]
    exact (vectorSpace 2).starProjection_inner_eq_zero J _ (includeVector 2 V).property
  have hOrth (G : TensorL2) (hG : G ∈ gradientSpace) : ⟪D, longitudinalL2 G⟫_ℝ = 0 := by
    have hc : IsClosed {x : TensorL2 | ⟪D, longitudinalL2 x⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner longitudinalL2.continuous) continuous_const
    exact closure_minimal (s := Set.range vectorGradient) (by
      rintro _ ⟨Y, rfl⟩
      exact hTest Y) hc hG
  obtain ⟨G, hG⟩ := hD
  change longitudinalL2 G.val = D at hG
  have hn := hOrth G.val G.property
  rw [hG] at hn
  exact ⟨U, (sub_eq_zero.mp (inner_self_eq_zero.mp hn)).symm⟩

private theorem vectorRate_ae (U : VectorField 2) (i j : Axis) :
    ⇑(rateValue (vectorRate U i j)) =ᵐ[volume]
      longitudinal (fun k x => scalarValue x (vectorComponent k U)) i j := by
  let A (i j : Axis) := rateValue (gradientRate i (vectorComponent j U))
  let u (k : Axis) (x : Space3) := scalarValue x (vectorComponent k U)
  have ha (i j : Axis) : ⇑(A i j) =ᵐ[volume] partialD (u j) i := gradientRate_ae i _
  have ht : ⇑(∑ k : Axis, A k k) =ᵐ[volume] divergence u :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun k _ => ha k k)
  have h₁ := (Lp.coeFn_add (A i j) (A j i)).trans ((ha i j).add (ha j i))
  have h₂ := (Lp.coeFn_smul (2 / 3 * kr i j) (∑ k : Axis, A k k)).trans
    (ht.const_smul (2 / 3 * kr i j))
  simp only [vectorRate, map_sub, map_add, map_smul, map_sum]
  exact (Lp.coeFn_sub _ _).trans (h₁.sub h₂)

/-- A smooth symmetric trace-free H² tensor with zero flat TT projection
is the longitudinal derivative of a strong Dirichlet vector field. -/
theorem exists_vectorField_of_longitudinal {M : Metric3}
    (hSmooth : ∀ i j : Axis, ∀ s : ℕ, ContDiff ℝ s (fun x => M x i j))
    (hLp : ∀ i j : Axis, ∀ a : List Axis, a.length ≤ 2 →
      MemLp (spatialDerivative (fun x => M x i j) a) 2 volume)
    (hSymm : ∀ x, (M x).IsSymm) (hTrace : ∀ x, (M x).trace = 0)
    (hTT : spatialTT.starProjection (spatialTensorL2 M (fun i j => hLp i j [] (by simp))) = 0) :
    ∃ U : VectorField 2, ∀ i j x,
      longitudinal (fun k y => scalarValue y (vectorComponent k U)) i j x = M x i j := by
  choose T hT using fun i j => rate_of_smooth _ (hSmooth i j) (hLp i j)
  let m := spatialTensorL2 M (fun i j => hLp i j [] (by simp))
  have he : tensorRates T zeroOrder = m := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    rw [tensorRates_zero]
    exact Lp.ext ((hT i j).trans (spatialTensorL2_ae _ i j).symm)
  have hSymmL2 (i j : Axis) : m (i,j) = m (j,i) := by
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae (fun a b => hLp a b [] (by simp)) i j,
      spatialTensorL2_ae (fun a b => hLp a b [] (by simp)) j i] with x h₁ h₂
    rw [show m (i,j) x = M x i j from h₁, show m (j,i) x = M x j i from h₂]
    exact (hSymm x).apply j i
  have hTraceL2 : ∑ i, m (i,i) = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Axis => m (i,i)),
      Lp.coeFn_zero ℝ 2 (volume : Measure Space3),
      eventually_all.mpr (fun i : Axis => spatialTensorL2_ae (fun a b => hLp a b [] (by simp)) i i)]
        with x hsum hz hdiag
    rw [hsum, hz, Pi.zero_apply]
    change (∑ i, m (i,i) x) = 0
    simp_rw [show ∀ i : Axis, m (i,i) x = M x i i from hdiag]
    exact hTrace x
  obtain ⟨G, hG, _⟩ := spatial_split hSymmL2 hTraceL2
  rw [show spatialTT.starProjection m = 0 from hTT, zero_add] at hG
  have hMem : tensorRates T zeroOrder ∈ longitudinalSpace := by
    rw [he]
    exact ⟨G, hG.symm⟩
  obtain ⟨U, hU⟩ := projection_zeroOrder T hMem
  refine ⟨U, fun i j x => ?_⟩
  have hl : rateValue (vectorRate U i j) = rateValue (T i j) := by
    rw [← tensorRates_zero, ← tensorRates_zero, tensorRates_vectorRate, hU]
  have hc : Continuous (longitudinal (fun k y => scalarValue y (vectorComponent k U)) i j) := by
    let B (k : Axis) := scalarDerivativeBCF [] (by simp) (vectorComponent k U)
    change Continuous (longitudinal (fun k => ⇑(B k)) i j)
    have hD (k l : Axis) : Continuous (partialD (B k) l) :=
      (partialD_smooth (m := 0) (scalarDerivativeBCF_contDiff _) l).continuous
    exact ((hD j i).add (hD i j)).sub (continuous_const.mul (continuous_finsetSum _ fun k _ => hD k k))
  have hae := (vectorRate_ae U i j).symm.trans (hl ▸ hT i j)
  exact congrFun (Measure.eq_of_ae_eq hae hc (hSmooth i j 0).continuous) x

end QG.Scalar.Geometry.Dirichlet
