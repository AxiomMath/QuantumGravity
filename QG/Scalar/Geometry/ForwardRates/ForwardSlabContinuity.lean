import QG.Scalar.Geometry.ForwardRates.ForwardGradientTime
import QG.Scalar.Geometry.ForwardRates.ForwardTensorMomentumTime
import QG.Scalar.Geometry.ForwardRates.ForwardEnergyTime

/-! Assembling the literal ADM rate bounds on the same free trajectory. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open private scalarConfigurationRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarTime
open private scalarMomentumRate from QG.Scalar.Geometry.ForwardRates.ForwardScalarMomentumTime
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- The scaled metric generator before removal of its trace. Its projected
gradient is the physical free tensor configuration rate. -/
def forwardTensorNativeGradient (f : ℝ → Amp) (solve : Solver) (s : ℝ)
    (i j k : Axis) : Function3 :=
  partialD (fun x => units.kappa⁻¹ *
    (Hamiltonian.generator units (Energy.data (f s)) (Energy.potentials (solve s (f s)))
      (1 + (solve s (f s)).2.1) (solve s (f s)).2.2 x).metric i j) k

/-- Uniform physical L² bounds on the four indicated generator rows on
the original slab. The configuration rows require one spatial derivative. -/
structure ForwardSlabRateBounds (K : Set ℝ) (f : ℝ → Amp) (solve : Solver) (C : ℝ) : Prop where
  nonnegative : 0 ≤ C
  tensorGradient (s : ℝ) (hs : s ∈ K) (i j k : Axis) :
    MemLp (partialD (forwardTensorConfigurationRate f solve s i j) k) 2 volume ∧
      lpNorm (partialD (forwardTensorConfigurationRate f solve s i j) k) 2 volume ≤ C
  tensorMomentum (s : ℝ) (hs : s ∈ K) (i j : Axis) :
    MemLp (forwardTensorMomentumRate f solve s i j) 2 volume ∧
      lpNorm (forwardTensorMomentumRate f solve s i j) 2 volume ≤ C
  scalarGradient (s : ℝ) (hs : s ∈ K) (k : Axis) :
    MemLp (partialD (scalarConfigurationRate f solve s) k) 2 volume ∧
      lpNorm (partialD (scalarConfigurationRate f solve s) k) 2 volume ≤ C
  scalarMomentum (s : ℝ) (hs : s ∈ K) :
    MemLp (scalarMomentumRate f solve s) 2 volume ∧ lpNorm (scalarMomentumRate f solve s) 2 volume ≤ C
  tensorNativeGradient (s : ℝ) (hs : s ∈ K) (i j k : Axis) :
    MemLp (forwardTensorNativeGradient f solve s i j k) 2 volume ∧
      lpNorm (forwardTensorNativeGradient f solve s i j k) 2 volume ≤ C

/-- The literal ADM rates give order-five continuity of the same
trajectory once they are bounded in the required spatial L² norms. -/
theorem radial_forward_slab_orderFive_of_rate_bounds
    {I K : Set ℝ} (hI : IsOpen I) (hK : Convex ℝ K) (hKI : K ⊆ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {B C : ℝ} (hB : 0 ≤ B) (hNorm : ∀ s ∈ K, xNorm 6 (f s) ≤ B)
    (hRates : ForwardSlabRateBounds K f solve C) :
    ContinuousOn (fun t => coordinates 5 (f t)) K := by
  let D := C + units.kappa * (3 * C)
  have hC := hRates.nonnegative
  have hκ : 0 ≤ units.kappa := (kappa_pos units).le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCD : C ≤ D := le_add_of_nonneg_right (by positivity)
  have hPD : units.kappa * (3 * C) ≤ D := le_add_of_nonneg_left hC
  have hf (s : ℝ) (hs : s ∈ K) := (hSlab.2 s (hKI hs)).1.1
  refine radial_forward_orderFive_of_physical_increments (B := 2 * B) (C := D)
    (by positivity) hD hf ?_ ?_
  · intro t u ht hu
    exact (xNorm_sub_le_add (hf u hu 6) (hf t ht 6)).trans
      ((add_le_add (hNorm u hu) (hNorm t ht)).trans_eq (by ring))
  intro t u ht hu c
  have hPos : position (f u - f t) c = position (f u) c - position (f t) c := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      (massRay_freeField_affine (hf u hu 2) (hf t ht 2) (-1)).1 c
  have hVel : velocity (f u - f t) c = velocity (f u) c - velocity (f t) c := by
    simpa only [sub_eq_add_neg, neg_one_smul] using
      (massRay_freeField_affine (hf u hu 2) (hf t ht 2) (-1)).2 c
  have hGrad (k : Axis) : partialD (position (f u - f t) c) k =
      partialD (position (f u) c) k - partialD (position (f t) c) k := by
    rw [hPos]
    exact spatialDerivative_sub_smooth (position_smooth_order (hf u hu) c)
      (position_smooth_order (hf t ht) c) [k]
  have hCL := mul_le_mul_of_nonneg_right hCD (abs_nonneg (u-t))
  rcases c with ⟨i,j⟩ | ⟨⟩
  · refine ⟨?_, fun k => ?_⟩
    · exact (radial_forward_slab_tensor_momentum_increment hI hK hKI hSlab
        hC hRates.tensorMomentum ht hu i j).2.trans (mul_le_mul_of_nonneg_right hPD (abs_nonneg _))
    · rw [hGrad]
      exact (radial_forward_slab_tensor_configuration_gradient_increment hI hK hKI hSlab i j k
        hC (fun s hs => hRates.tensorGradient s hs i j k) ht hu).2.trans hCL
  · refine ⟨?_, fun k => ?_⟩
    · rw [hVel]
      exact (radial_slab_l2_increment_of_rate hI hK hKI
        (F := fun s => velocity (f s) sc) (D := scalarMomentumRate f solve)
        (by simpa using ((hSlab.1 1).2.2 sc).2)
        (fun s hs x => ((hSlab.2 s hs).2.2.2 x).1.2.2) hC hRates.scalarMomentum ht hu).2.trans hCL
    · rw [hGrad]
      exact (radial_slab_l2_gradient_increment_of_rate hI hK hKI
        (F := fun s => position (f s) sc) (D := scalarConfigurationRate f solve)
        (by simpa using ((hSlab.1 2).2.2 sc).1)
        (fun s hs x => (radial_slab_free_metric_scalar_rates hI hSlab hs x).2.1) k hC
        (fun s hs => hRates.scalarGradient s hs k) ht hu).2.trans hCL

end QG.Scalar.Geometry.Dirichlet
