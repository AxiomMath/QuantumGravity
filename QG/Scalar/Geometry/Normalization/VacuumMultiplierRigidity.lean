import QG.Scalar.Geometry.Spacetime.ConformalVacuumRigidity
import QG.Scalar.Geometry.MassVariation.MassRayWeakMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayPhysicalMultipliers

/-! Rigidity of the physical lapse and shift on the stationary vacuum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical
open QG.ScalarModel.BH (units)

set_option synthInstance.maxSize 2048

@[reducible] private local instance vacuumRigidityNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance vacuumRigidityInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private vacuumStationary vacuumSmooth vacuumValues vacuumRates flatValueCoordinates flatDet
  from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private theorem vacuum_kernel_memLp (i j : AuxiliaryJet) :
    MemLp (canonicalHessianKernel units 0 0 i j) (coefficientExponent i j) volume := by
  have hV : (∀ x : Space3, flatValueCoordinates ∈ ({flatValueCoordinates} : Set ValueCoordinates)) :=
    fun _ => mem_singleton _
  have h := fieldHessianCoefficient_memLp units
    (V := fun _ : Space3 => flatValueCoordinates) (D := fun _ : Space3 => (0 : RateCoordinates))
    continuous_const continuous_const (show MemLp (0 : Space3 → RateCoordinates) 3 volume from MemLp.zero)
    isCompact_singleton (by
      intro V hV
      rw [mem_singleton_iff.mp hV]
      exact flatDet) hV i j
  change MemLp (fun x => densityJetCoefficient units (baseDensityValues units 0 0 x)
    (baseDensityRates units 0 0 x) i j) (coefficientExponent i j) volume
  simpa only [fieldHessianCoefficient, vacuumValues, vacuumRates] using h

/-- The globally flat stationary slice is the only stationary vacuum
slice with auxiliary slots in the order-six Dirichlet completion.
The multiplier proof tests the exact affine lapse-shift change against
the weak vacuum inverse, with compact tests in spatial Lebesgue measure. -/
theorem stationary_vacuum_eq_zero_of_strong_representation
    {a : Aux} (hs : Energy.Stationary units 0 0 a)
    (u : AuxiliarySlot → ScalarCompletion 6)
    (hu : ∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x) : a = 0 := by
  let K : WeakHessianCoefficients := fun i j => (vacuum_kernel_memLp i j).toLp _
  have hK (i j : AuxiliaryJet) : K.kernel i j =ᵐ[volume] canonicalHessianKernel units 0 0 i j :=
    (vacuum_kernel_memLp i j).coeFn_toLp
  have h₀ := vacuumStationary units
  have hY := vacuumSmooth units
  have hZ : ∀ f ∈ auxFields (0 : Aux), ContDiff ℝ 2 f := fun f hf => (h₀.regular f hf).1 2
  have ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f := fun f hf => (hs.regular f hf).1 2
  have hp := stationary_vacuum_primal_eq_zero hs
  have hslot (k : Option Axis) : auxiliarySlot a (false,k) = 0 := by
    rcases k with _ | i
    · exact congrArg Prod.fst hp
    · exact congrFun (congrArg Prod.snd hp) i
  have hm (x : Space3) : IsMultiplierJet (auxiliaryJetAt a x) := by
    intro k
    refine ⟨?_, fun i => ?_⟩
    · change auxiliarySlot a (false,k) x = 0
      rw [hslot]
      rfl
    · change partialD (auxiliarySlot a (false,k)) i x = 0
      rw [hslot, partialD_zero]
      rfl
  obtain ⟨C,hC⟩ := vacuum_inverseBound units
  obtain ⟨T,hT,hInv⟩ := weakHessianOperator_matches_entrance h₀ hY hC K hK
  have hb := weakMultiplierCorrection_norm_le (Energy.regularPoint_of_stationary h₀ hY)
    hY hZ ha hm (by simpa only [zero_add] using hs) K hK u hu 0
    (fun v hv => by rw [inner_zero_left, stationary_compact_weak_zero h₀ hY v hv]) T
    (e := 0) hC.1.le (by simp) hInv (by rw [hT, sub_self]; exact le_of_eq ContinuousLinearMap.opNorm_zero)
  have hzero : strongAuxiliaryForget u = 0 := by
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa only [norm_zero, mul_zero] using hb) (norm_nonneg _)
  apply auxiliary_eq_of_weakAuxiliaryOfStrong_eq hu (v := fun _ => 0)
    (by rintro ⟨(_ | _), (_ | _)⟩ x <;> simp [auxiliarySlot])
  change strongAuxiliaryForget u = weakAuxiliaryOfStrong (fun _ => 0)
  rw [hzero]
  rfl

end QG.Scalar.Geometry.Dirichlet
