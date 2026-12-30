import QG.Scalar.Scattering.Collision.Generators.FullTruncatedTaylor
import QG.Scalar.Scattering.Collision.Generators.OrdinaryFixedBand
import QG.Scalar.Scattering.Products.OrderedCollisionSupport

/-! Split the retained actual conserving core operator into individual degrees. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private OrdinaryBandReserve.countBound from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
open private higherOrdinaryBlock_liftIntegrable_of_univ from QG.Scalar.Scattering.Collision.Generators.OrdinaryDegreeTail
open private adjustedPairBlock_liftIntegrable originalMarkBlock_liftIntegrable
  symmetric_adjustedPairBlock from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)

private def degreeBaseBlock (A : CollisionData) (c : Constants) (j : ℕ) : BlockLaw :=
  if j = 4 then pairOnlyBlock (pairKernel A c true)
  else if j = 5 then originalMarkBlock A c + addedMarkBlock A c else 0

private theorem degreeBaseBlock_support (j r s : ℕ) (he : r+s ≠ j) :
    degreeBaseBlock A c j r s = 0 := by
  have h22 : j = 4 → (r,s) ≠ (2,2) := by rintro rfl h; cases h; omega
  have h23 : j = 5 → (r,s) ≠ (2,3) := by rintro rfl h; cases h; omega
  have h32 : j = 5 → (r,s) ≠ (3,2) := by rintro rfl h; cases h; omega
  unfold degreeBaseBlock
  split
  next hj => simp [pairOnlyBlock, h22 hj]
  next =>
    split
    next hj => simp [originalMarkBlock, addedMarkBlock, h23 hj, h32 hj]
    next => rfl

private theorem zero_liftIntegrable : CollisionLiftIntegrable p (0 : BlockLaw) := by
  intro r s n hr hs u v β
  have he (k : Shell n) : spectatorColumn (x := x) (0 : BlockLaw) r s n u v β k = 0 := by
    funext z
    simp [spectatorColumn, contraction]
  simp [he]

private theorem zero_countBound : CollisionLiftCountBound p (0 : BlockLaw) := by
  refine fun D => ⟨0, le_rfl, fun _ u v _ _ _ => ?_⟩
  have he : collisionCoreElement p 0 u v = 0 := by
    unfold collisionCoreElement liftElement
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun n _ => lifted_zero_block p _ _ _ _ u v rfl
  simp [he]

private theorem degreeBaseBlock_symmetric (j : ℕ) : SymmetricBlocks (degreeBaseBlock A c j) := by
  unfold degreeBaseBlock
  split
  · exact symmetric_adjustedPairBlock A c
  · split
    · exact symmetricBlocks_add (symmetric_originalMarkBlock A c) (symmetric_addedMarkBlock A c)
    · intro r s q q' i k _
      simp

include h in
private theorem degreeBaseBlock_integrable (j : ℕ) : CollisionLiftIntegrable p (degreeBaseBlock A c j) := by
  unfold degreeBaseBlock
  split
  · exact adjustedPairBlock_liftIntegrable p A
  · split
    · exact collisionLiftIntegrable_add (originalMarkBlock_liftIntegrable p A h.ratio_eq)
        (addedMarkBlock_lift_integrable p A h.mark_radius)
    · exact zero_liftIntegrable

include h in
private theorem degreeBaseBlock_countBound (j : ℕ) : CollisionLiftCountBound p (degreeBaseBlock A c j) := by
  unfold degreeBaseBlock
  split
  · exact pairOnlyBlock_count_bound p _ (measurable_pairKernel A c true)
      (pairFibreSchurBound_energyNormalized A c true)
  · split
    · exact collisionLiftCountBound_add (originalMarkBlock_liftIntegrable p A h.ratio_eq)
        (addedMarkBlock_lift_integrable p A h.mark_radius)
        (originalMarkBlock_count_bound p A h.ratio_eq)
        (addedMarkBlock_count_bound p A h.mark_radius)
    · exact zero_countBound

/-- The actual degree-(j) law, including both marks and the ordinary law at degree five. -/
def fixedDegreeBlock (A : CollisionData) (c : Constants) (j : ℕ) : BlockLaw :=
  degreeBaseBlock A c j + higherOrdinaryBlock A c {j}

theorem fixedDegreeBlock_support {j r s : ℕ} (he : r+s ≠ j) : fixedDegreeBlock A c j r s = 0 := by
  simp [fixedDegreeBlock, degreeBaseBlock_support j r s he, higherOrdinaryBlock, he]

theorem fixedDegreeBlock_symmetric (j : ℕ) : SymmetricBlocks (fixedDegreeBlock A c j) :=
  symmetricBlocks_add (degreeBaseBlock_symmetric j) (symmetric_higherOrdinaryBlock A c {j})

include h in
theorem fixedDegreeBlock_integrable (j : ℕ) : CollisionLiftIntegrable p (fixedDegreeBlock A c j) :=
  collisionLiftIntegrable_add (h.degreeBaseBlock_integrable j)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary {j})

include h hreserve in
theorem fixedDegreeBlock_countBound (j : ℕ) : CollisionLiftCountBound p (fixedDegreeBlock A c j) :=
  collisionLiftCountBound_add (h.degreeBaseBlock_integrable j)
    (higherOrdinaryBlock_liftIntegrable_of_univ h.integrable_ordinary {j})
    (h.degreeBaseBlock_countBound j) (OrdinaryBandReserve.countBound hreserve {j})

def fixedDegreeCoreOperator (j : ℕ) : PartialOp x.H :=
  collisionLiftCoreOperator (fixedDegreeBlock_symmetric (A := A) (c := c) j)
    (h.fixedDegreeBlock_integrable j) (h.fixedDegreeBlock_countBound hreserve j)

theorem fixedDegreeCoreOperator_energy (j : ℕ) (D : ℝ) (u : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) : boundedEnergy x D (h.fixedDegreeCoreOperator hreserve j u) :=
  collisionLiftCoreOperator_energy _ _ _ D u hu

theorem fixedDegreeCoreOperator_count (j N : ℕ) (u : collisionCoreSubmodule x)
    (hu : finiteCount x N u) : finiteCount x (N+j) (h.fixedDegreeCoreOperator hreserve j u) :=
  collisionLiftCoreOperator_count_of_upper_jump _ j
    (fun _ _ he => fixedDegreeBlock_support (by omega)) _ _ u hu

def fixedDegreeCoreStep (j : ℕ) : Module.End ℂ (collisionCoreSubmodule x) :=
  (h.fixedDegreeCoreOperator hreserve j).toFun.codRestrict _ fun u => by
    obtain ⟨N, D, hD, hN⟩ := u.property
    exact ⟨N+j, D, h.fixedDegreeCoreOperator_energy hreserve j D u hD,
      h.fixedDegreeCoreOperator_count hreserve j N u hN⟩

theorem fixedDegreeCoreStep_inner (j : ℕ) (u v : collisionCoreSubmodule x) :
    ⟪(v : x.H.E), (h.fixedDegreeCoreStep hreserve j u : x.H.E)⟫_ℂ =
      collisionCoreElement p (fixedDegreeBlock A c j) u v :=
  collisionLiftCoreOperator_inner _ _ _ u v

private theorem fixedDegreeBlock_apply (j r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    fixedDegreeBlock A c j r s = if r+s = j then prescribedBlock A c true r s else 0 := by
  by_cases he : r+s = j
  · subst j
    rw [ite_eq_left rfl, prescribedBlock_true_eq_pair_and_marks_add_ordinary A c r s hr hs]
    by_cases h4 : r+s = 4
    · obtain ⟨rfl, rfl⟩ : r = 2 ∧ s = 2 := by omega
      simp [fixedDegreeBlock, degreeBaseBlock, higherOrdinaryBlock, adjustedPairAndMarksBlock,
        originalMarkBlock, addedMarkBlock]
    · by_cases h5 : r+s = 5
      · have h22 : (r,s) ≠ (2,2) := by rintro h; cases h; omega
        simp [fixedDegreeBlock, degreeBaseBlock, higherOrdinaryBlock, adjustedPairAndMarksBlock,
          h5, pairOnlyBlock, h22, Pi.add_apply]
      · have h22 : (r,s) ≠ (2,2) := by rintro h; cases h; omega
        have h23 : (r,s) ≠ (2,3) := by rintro h; cases h; omega
        have h32 : (r,s) ≠ (3,2) := by rintro h; cases h; omega
        simp [fixedDegreeBlock, degreeBaseBlock, higherOrdinaryBlock, adjustedPairAndMarksBlock,
          h4, h5, pairOnlyBlock, originalMarkBlock, addedMarkBlock, h22, h23, h32, Pi.add_apply]
  · rw [ite_eq_right he, fixedDegreeBlock_support he]

private theorem truncatedBlock_apply (d r s : ℕ) (hd : 3 ≤ d) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    truncatedBlock A c d r s = if r+s ≤ d+2 then prescribedBlock A c true r s else 0 := by
  by_cases he : r+s ≤ d+2
  · rw [ite_eq_left he, prescribedBlock_true_eq_pair_and_marks_add_ordinary A c r s hr hs]
    simp [truncatedBlock, higherOrdinaryBlock, he, Pi.add_apply]
  · have h22 : (r,s) ≠ (2,2) := by rintro hj; cases hj; omega
    have h23 : (r,s) ≠ (2,3) := by rintro hj; cases hj; omega
    have h32 : (r,s) ≠ (3,2) := by rintro hj; cases hj; omega
    simp [truncatedBlock, higherOrdinaryBlock, he, adjustedPairAndMarksBlock,
      pairOnlyBlock, originalMarkBlock, addedMarkBlock, h22, h23, h32, Pi.add_apply]

private theorem collisionLiftIntegrable_sum {ι : Type*} (s : Finset ι) (B : ι → BlockLaw)
    (hB : ∀ j ∈ s, CollisionLiftIntegrable p (B j)) :
    CollisionLiftIntegrable p (∑ j ∈ s, B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_liftIntegrable (p := p))
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact collisionLiftIntegrable_add (hB j (Finset.mem_insert_self _ _))
      (ih fun a ha => hB a (Finset.mem_insert_of_mem ha))

private theorem collisionCoreElement_sum {ι : Type*} (s : Finset ι) (B : ι → BlockLaw)
    (hB : ∀ j ∈ s, CollisionLiftIntegrable p (B j)) (u v : collisionCoreSubmodule x) :
    collisionCoreElement p (∑ j ∈ s, B j) u v =
      ∑ j ∈ s, collisionCoreElement p (B j) u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold collisionCoreElement liftElement
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun n _ => lifted_zero_block p _ _ _ _ u v rfl
  | insert j s hjs ih =>
    simp only [Finset.sum_insert hjs]
    rw [collisionCoreElement_add_blocks (hB j (Finset.mem_insert_self _ _))
      (collisionLiftIntegrable_sum s B (fun a ha => hB a (Finset.mem_insert_of_mem ha)))]
    rw [ih (fun a ha => hB a (Finset.mem_insert_of_mem ha))]

/-- The retained actual graph is the finite sum of its fixed-degree graphs on the common core. -/
theorem truncatedCoreStep_sum_fixed (d : ℕ) (hd : 3 ≤ d) :
    h.truncatedCoreStep hreserve d = ∑ j : Fin (d+3), h.fixedDegreeCoreStep hreserve j := by
  ext u
  apply (dense_collisionCore x).denseRange_val.eq_of_inner_right ℂ
  intro v
  let z : collisionCoreSubmodule x := v
  change ⟪(z : x.H.E), h.truncatedCoreOperator hreserve d u⟫_ℂ =
    ⟪(z : x.H.E), ((∑ j : Fin (d+3), h.fixedDegreeCoreStep hreserve j) u : x.H.E)⟫_ℂ
  rw [LinearMap.sum_apply, Submodule.coe_sum, inner_sum]
  refine (collisionLiftCoreOperator_inner _ _ _ u z).trans ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun j _ => (h.fixedDegreeCoreStep_inner hreserve j u z).symm))
  rw [← collisionCoreElement_sum Finset.univ (fun j : Fin (d+3) => fixedDegreeBlock A c j)
    (fun j _ => h.fixedDegreeBlock_integrable j) u z]
  apply collisionCoreElement_congr_active _ u z
  intro r s hr hs
  rw [truncatedBlock_apply d r s hd hr hs]
  simp only [Finset.sum_apply, fixedDegreeBlock_apply _ r s hr hs]
  by_cases he : r+s ≤ d+2
  · let j : Fin (d+3) := ⟨r+s, by omega⟩
    rw [ite_eq_left he, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [j]
    · intro i _ hi
      exact ite_eq_right (fun hh => hi (Fin.ext hh.symm))
  · rw [ite_eq_right he, Finset.sum_eq_zero]
    intro i _
    exact ite_eq_right (by have := i.isLt; omega)


end FullCollisionCoreBounds
end QG.Scalar.Scattering
