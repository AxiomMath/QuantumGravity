import QG.Geometry.Hamiltonian.TTProjection
import QG.Canonical.EnergyBoundary
import QG.Scalar.Geometry.Dirichlet.FreeTransverse
import QG.Scalar.Geometry.Dirichlet.WeakCritical

/-! Identification of spatial TT fields by Schwartz tensor tests. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Approximation

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- Pointwise transverse-traceless equations with square-integrable entries. -/
structure SpatialTT (A : Metric3) : Prop where
  smooth : MatSmooth 1 A
  squareIntegrable : ∀ i j, MemLp (fun x => A x i j) 2 volume
  symmetric : ∀ x, (A x).IsSymm
  trace : ∀ x, (A x).trace = 0
  divergence : ∀ j x, ∑ i, partialD (fun r => A r i j) i x = 0

def spatialTensorL2 (A : Metric3) (h : ∀ i j, MemLp (fun x => A x i j) 2 volume) :
    TensorL2 :=
  WithLp.toLp 2 (fun i : Axis × Axis => (h i.1 i.2).toLp (fun x => A x i.1 i.2))

theorem spatialTensorL2_ae {A : Metric3}
    (h : ∀ i j, MemLp (fun x => A x i j) 2 volume) (i j : Axis) :
    ⇑(spatialTensorL2 A h (i,j)) =ᵐ[volume] fun x => A x i j :=
  (h i j).coeFn_toLp

private theorem inner_spatial_entry {A : Metric3}
    (h : ∀ i j, MemLp (fun x => A x i j) 2 volume) (i j : Axis) (f : Test) :
    ⟪spatialTensorL2 A h (i,j), scalarL2 f⟫_ℝ = ∫ x, A x i j * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialTensorL2_ae h i j, f.coeFn_toLp 2 volume] with x hA hf
  change ⟪spatialTensorL2 A h (i,j) x, f.toLp 2 volume x⟫_ℝ = _
  rw [hA, hf, Real.inner_apply, mul_comm]

private theorem l2_divergence_test {A : Metric3} (h : SpatialTT A)
    (j : Axis) (f : Test) :
    (∑ i, ∫ x, A x i j * testD i f x) = 0 := by
  let v (i : Axis) (x : Space3) := A x i j
  have hv : Current v := fun i => h.smooth i j
  have hc : Current (fun i x => f x * v i x) := fun i => (f.smooth 1).mul (hv i)
  have hdiv (x : Space3) : divergence (fun i x => f x * v i x) x =
      ∑ i, v i x * testD i f x := by
    unfold divergence
    have he (i : Axis) :
        partialD (fun x => f x * v i x) i x =
          f x * partialD (v i) i x + v i x * testD i f x := by
      rw [testD_apply, partialD_mul ((f.smooth 1).differentiable one_ne_zero x)
        ((hv i).differentiable one_ne_zero x)]
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i, partialD (v i) i x) = 0 from h.divergence j x, mul_zero, zero_add]
  have hi (i : Axis) : Integrable (fun x => v i x * testD i f x) :=
    (h.squareIntegrable i j).integrable_mul ((testD i f).memLp 2 volume)
  have hD : Integrable (divergence (fun i x => f x * v i x)) := by
    rw [funext hdiv]
    exact integrable_finsetSum _ fun i _ => hi i
  have hz := QG.Canonical.Energy.divergence_zero_mul_memLp (f.memLp 6 volume)
    (fun i => h.squareIntegrable i j) hc hD
  rw [funext hdiv, integral_finsetSum _ (fun i _ => hi i)] at hz
  exact hz

theorem spatialTensorL2_weakTT {A : Metric3} (h : SpatialTT A) :
    WeakTT (spatialTensorL2 A h.squareIntegrable) := by
  constructor
  · intro i j
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae h.squareIntegrable i j,
      spatialTensorL2_ae h.squareIntegrable j i] with x hi hj
    rw [hi, hj, (h.symmetric x).apply i j]
  · apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum (μ := (volume : Measure Space3))
      (s := Finset.univ) (f := fun i => spatialTensorL2 A h.squareIntegrable (i,i)),
      Lp.coeFn_zero ℝ 2 (volume : Measure Space3),
      eventually_all.mpr (fun i : Axis => spatialTensorL2_ae h.squareIntegrable i i)] with x hs hz hx
    rw [hs, hz, Pi.zero_apply]
    change (∑ i, spatialTensorL2 A h.squareIntegrable (i,i) x) = 0
    simp_rw [hx]
    exact h.trace x
  · intro j f
    simp_rw [inner_spatial_entry]
    exact l2_divergence_test h j f

theorem spatialTensorL2_inner {M : Metric3} (hM : ∀ i j, MemLp (fun x => M x i j) 2 volume)
    (q : TT) : ⟪spatialTensorL2 M hM, tensorL2 q.val⟫_ℝ =
        ∫ x, dot3 (M x) (Matrix.of fun i j => q.val i j x) := by
  have hi (i j : Axis) : Integrable (fun x => M x i j * q.val i j x) :=
    (hM i j).integrable_mul ((q.val i j).memLp 2 volume)
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorL2_apply, inner_spatial_entry, dot3, Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hi i j)).symm

/-- Equality against every Schwartz TT momentum test determines a smooth
(L^2) transverse-traceless tensor at every point. -/
theorem SpatialTT.eq_of_schwartz_tests {A B : Metric3} (hA : SpatialTT A) (hB : SpatialTT B)
    (h : ∀ q : TT, (∫ x, dot3 (A x) (Matrix.of fun i j => q.val i j x)) =
      ∫ x, dot3 (B x) (Matrix.of fun i j => q.val i j x)) :
    A = B := by
  have he {M : Metric3} (hM : SpatialTT M) (q : TT) := spatialTensorL2_inner hM.squareIntegrable q
  have hL := (spatialTensorL2_weakTT hA).ext (spatialTensorL2_weakTT hB)
    (fun q => (he hA q).trans ((h q).trans (he hB q).symm))
  funext x
  ext i j
  have hf := (spatialTensorL2_ae hA.squareIntegrable i j).symm.trans
    ((congrArg (fun d : TensorL2 => (d (i,j) : Function3)) hL).eventuallyEq.trans
      (spatialTensorL2_ae hB.squareIntegrable i j))
  exact congrFun (Measure.eq_of_ae_eq hf (hA.smooth i j).continuous (hB.smooth i j).continuous) x

private theorem compact_derivative {f : Test} (hf : HasCompactSupport ⇑f) (i : Axis) :
    HasCompactSupport ⇑(testD i f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    (subset_closure.trans (SchwartzMap.tsupport_lineDerivOp_subset (axis i) f))

private theorem compact_transverseTest {f : Test} (hf : HasCompactSupport ⇑f) (i j : Axis) :
    HasCompactSupport ⇑(transverseTest i j f) := by
  have hLap : HasCompactSupport ⇑(testLap f) := by
    apply HasCompactSupport.of_support_subset_isCompact hf
    intro x hx
    by_contra h
    apply hx
    simp only [testLap, _root_.sum_apply, ContinuousLinearMap.comp_apply]
    apply Finset.sum_eq_zero
    intro k _
    apply Function.notMem_support.mp
    intro he
    apply h
    exact ((SchwartzMap.tsupport_lineDerivOp_subset (axis k) (testD k f)).trans
      (SchwartzMap.tsupport_lineDerivOp_subset (axis k) f)) (subset_closure he)
  change HasCompactSupport (kr i j • (testLap f : Space3 → ℝ) - ⇑(testD i (testD j f)))
  exact hLap.smul_left.sub (compact_derivative (compact_derivative hf j) i)

private theorem compact_transverseBlock {f : Test} (hf : HasCompactSupport ⇑f) (k l i j : Axis) :
    HasCompactSupport ⇑((transverseBlock k l f).val i j) := by
  rw [transverseBlock_apply]
  change HasCompactSupport ((2 : ℝ)⁻¹ • (⇑(transverseTest i k (transverseTest j l f)) +
    ⇑(transverseTest i l (transverseTest j k f)) - ⇑(transverseTest i j (transverseTest k l f))))
  exact (((compact_transverseTest (compact_transverseTest hf j l) i k).add
    (compact_transverseTest (compact_transverseTest hf j k) i l)).sub
    (compact_transverseTest (compact_transverseTest hf k l) i j)).smul_left

/-- Compactly supported TT tests determine the transverse-traceless
projection of any square-integrable tensor on Euclidean space. -/
theorem projectTT_eq_of_compact_tests {u v : TensorL2}
    (h : ∀ q : TT, (∀ i j, HasCompactSupport ⇑(q.val i j)) →
      ⟪u, tensorL2 q.val⟫_ℝ = ⟪v, tensorL2 q.val⟫_ℝ) :
    spatialTT.starProjection u = spatialTT.starProjection v := by
  let w := spatialTT.starProjection u - spatialTT.starProjection v
  have hw : WeakTT w := spatialTT.sub_mem (spatialTT.starProjection_apply_mem u)
    (spatialTT.starProjection_apply_mem v)
  apply sub_eq_zero.mp
  ext ⟨k,l⟩ : 1
  change w (k,l) = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine dense_bilap_L2.induction_on (p := fun g => ⟪w (k,l), g⟫_ℝ = 0) (w (k,l))
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun g => ?_
  refine Dirichlet.dense_compactTest.induction_on
    (p := fun f => ⟪w (k,l), scalarL2 (testLap (testLap f))⟫_ℝ = 0) g ?_ ?_
  · exact isClosed_eq (continuous_const.inner (scalarL2.continuous.comp
      (testLap.continuous.comp testLap.continuous))) continuous_const
  · intro f
    rw [← hw.block k l, show w = _ from rfl, inner_sub_left]
    have hq := Submodule.starProjection_eq_self_iff.mpr (tensorL2_mem (transverseBlock k l f.val))
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right,
      hq, h _ (compact_transverseBlock f.property k l), sub_self]

end QG.Scalar.Geometry
