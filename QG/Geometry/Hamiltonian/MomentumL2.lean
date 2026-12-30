import QG.Geometry.Hamiltonian.TTProjection
import QG.Geometry.Hamiltonian.TTClosed

/-! Embedding the weighted momenta into spatial L², preserving TT. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel Approximation

set_option synthInstance.maxSize 1024
variable {s : ℕ}

private theorem mem_weight_seven : MemLp (weight 7) 2 volume := by
  apply (memLp_two_iff_integrable_sq (weightBCF 7).continuous.aestronglyMeasurable).mpr
  change Integrable (fun x => weight 7 x ^ 2)
  simp only [← weight_mul]
  exact weight_integrable (by decide)

theorem sobMemL2 (u : Sob (s+1) 1) : MemLp (⇑(sobValue s 1 u)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (sobValue s 1 u).continuous.aestronglyMeasurable).mpr
  have hf := sobValue_falls s 1 u
  simpa only [pow_two] using (hf.mul hf).integrable (by decide)

def sobL2 (s : ℕ) : Sob (s+1) 1 →L[ℝ] RealL2 := by
  let L : Sob (s+1) 1 →ₗ[ℝ] RealL2 :=
    { toFun := fun u => (sobMemL2 u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp)
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by simp) }
  let w := mem_weight_seven.toLp (weight 7)
  refine L.mkContinuous (‖w‖ * ‖sobWeightedValue s 1‖) fun u => ?_
  rw [mul_assoc, mul_comm ‖w‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  change ∀ᵐ x ∂volume, ‖(sobMemL2 u).toLp _ x‖ ≤ _ * ‖mem_weight_seven.toLp _ x‖
  filter_upwards [(sobMemL2 u).coeFn_toLp, mem_weight_seven.coeFn_toLp] with x hu hw
  rw [hu, hw, Real.norm_of_nonneg (weight_pos _ _).le, mul_comm]
  exact sobValue_bound s 1 u x

theorem sobL2_test (s : ℕ) (f : Test) : sobL2 s (includeTest (s+1) 1 f) = scalarL2 f := by
  apply Lp.ext
  refine (sobMemL2 _).coeFn_toLp.trans ?_
  rw [sobValue_test]
  exact (f.coeFn_toLp 2 volume).symm

def momentumL2 (s : ℕ) : SobMatrix (s+1) 1 →L[ℝ] TensorL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => RealL2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i =>
      sobL2 s ∘L ContinuousLinearMap.proj i.2 ∘L ContinuousLinearMap.proj i.1

theorem momentumL2_apply (M : SobMatrix (s+1) 1) (i j : Axis) :
    momentumL2 s M (i,j) = sobL2 s (M i j) := rfl

theorem momentumL2_include (s : ℕ) (z : Slice) :
    momentumL2 s (includeSlice (s+1) 1 z).1 = tensorL2 z.1.val := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  rw [momentumL2_apply, tensorL2_apply]
  exact sobL2_test s (z.1.val i j)

private theorem momentumL2_preserves (s : ℕ) (U : SobSlice (s+1) 1)
    (h : U ∈ closure (Set.range (includeSlice (s+1) 1))) :
    momentumL2 s U.1 ∈ spatialTT := by
  let P := fun Z : SobSlice (s+1) 1 => momentumL2 s Z.1
  have hc : IsClosed (P ⁻¹' (spatialTT : Set TensorL2)) :=
    spatialTT_closed.preimage ((momentumL2 s).continuous.comp continuous_fst)
  have hi : Set.range (includeSlice (s+1) 1) ⊆ P ⁻¹' (spatialTT : Set TensorL2) := by
    rintro _ ⟨z, rfl⟩
    change momentumL2 s (includeSlice (s+1) 1 z).1 ∈ spatialTT
    rw [momentumL2_include]
    exact tensorL2_mem z.1
  exact closure_minimal hi hc h

theorem momentumL2_mem (M : SobMatrix (s+3) 1)
    (ht : TensorTT (fun i j => sobValue (s+2) 1 (M i j))) : momentumL2 (s+2) M ∈ spatialTT := by
  exact momentumL2_preserves (s+2) (M, 0) (tt_slice_approx le_rfl (M, 0) ht)

end QG.Geometry
