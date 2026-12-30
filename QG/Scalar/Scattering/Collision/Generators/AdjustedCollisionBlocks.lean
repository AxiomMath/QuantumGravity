import QG.Scalar.Scattering.Collision.Occupation.AddedMarkCountBound
import QG.Scalar.Scattering.Collision.Generators.CollisionLiftAddition
import QG.Scalar.Scattering.Collision.Generators.OrdinaryBandSum
import QG.Scalar.Scattering.PairComparison.PairGenerator

/-! The adjusted pair and both signed marked contributions in the full law. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- The adjusted pair and both marks, each in its prescribed orientation. -/
def adjustedPairAndMarksBlock (A : CollisionData) (c : Constants) : BlockLaw :=
  (pairOnlyBlock (pairKernel A c true) + originalMarkBlock A c) + addedMarkBlock A c

/-- The full prescription splits exactly on each arity used by the lift. -/
theorem prescribedBlock_true_eq_pair_and_marks_add_ordinary (A : CollisionData) (c : Constants)
    (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    prescribedBlock A c true r s =
      (adjustedPairAndMarksBlock A c + higherOrdinaryBlock A c univ) r s := by
  by_cases h₂₂ : (r,s) = (2,2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂₂
    simp [adjustedPairAndMarksBlock, prescribedBlock, originalMarkBlock, addedMarkBlock,
      higherOrdinaryBlock]
  by_cases h₂₃ : (r,s) = (2,3)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂₃
    funext p q i j
    simp [adjustedPairAndMarksBlock, pairOnlyBlock, prescribedBlock, higherOrdinaryBlock, addedMarkKernel]
  by_cases h₃₂ : (r,s) = (3,2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₃₂
    funext q p j i
    simp [adjustedPairAndMarksBlock, pairOnlyBlock, prescribedBlock, higherOrdinaryBlock, addedMarkKernel]
  have hd : 5 ≤ r+s := by
    by_contra h
    exact h₂₂ (Prod.ext (by omega) (by omega))
  have hp : prescribedBlock A c true r s = ordinaryBlock A c := by
    unfold prescribedBlock
    split <;> simp_all
  simp [hp, adjustedPairAndMarksBlock, pairOnlyBlock, originalMarkBlock, addedMarkBlock,
    higherOrdinaryBlock, hd, h₂₂, h₂₃, h₃₂]

/-- The pair and marked subtotal raises occupation by at most one. -/
theorem adjustedPairAndMarksBlock_upper_count (A : CollisionData) (c : Constants)
    (r s : ℕ) (h : r + 1 < s) : adjustedPairAndMarksBlock A c r s = 0 := by
  have h₂₂ : (r,s) ≠ (2,2) := by rintro h'; obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'; omega
  have h₂₃ : (r,s) ≠ (2,3) := by rintro h'; obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'; omega
  have h₃₂ : (r,s) ≠ (3,2) := by rintro h'; obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h'; omega
  simp [adjustedPairAndMarksBlock, pairOnlyBlock, originalMarkBlock, addedMarkBlock, h₂₂, h₂₃, h₃₂]

private theorem symmetric_adjustedPairBlock (A : CollisionData) (c : Constants) :
    SymmetricBlocks (pairOnlyBlock (pairKernel A c true)) := by
  intro r s p q i j h
  by_cases h₂₂ : (r,s) = (2,2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂₂
    simpa only [pairOnlyBlock_two_two] using pairKernel_adjoint A c true p q i j h
  · have h₂₂' : (s,r) ≠ (2,2) := fun h => h₂₂ (congrArg Prod.swap h)
    simp [pairOnlyBlock, h₂₂, h₂₂']

theorem symmetric_adjustedPairAndMarksBlock (A : CollisionData) (c : Constants) :
    SymmetricBlocks (adjustedPairAndMarksBlock A c) :=
  symmetricBlocks_add (symmetricBlocks_add (symmetric_adjustedPairBlock A c)
    (symmetric_originalMarkBlock A c)) (symmetric_addedMarkBlock A c)

private theorem adjustedPairBlock_liftIntegrable (p : Packets x) (A : CollisionData) :
    CollisionLiftIntegrable p (pairOnlyBlock (pairKernel A c true)) := by
  intro r s n hr hs u v β
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hi : Integrable (fun z : Shell n × (Shell r × Shell s) =>
      spectatorColumn (x := x) (pairOnlyBlock (pairKernel A c true)) r s n u v β z.1 z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
    by_cases h₂₂ : (r,s) = (2,2)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂₂
      obtain ⟨_, D, hu, _⟩ := u.property
      obtain ⟨_, E, hv, _⟩ := v.property
      have hu' : boundedEnergy x (max D E) u := (boundedEnergy_iff _ _).mpr fun k =>
        ((boundedEnergy_iff D _).mp hu k).mono fun _ hk h => hk ((le_max_left D E).trans_lt h)
      have hv' : boundedEnergy x (max D E) v := (boundedEnergy_iff _ _).mpr fun k =>
        ((boundedEnergy_iff E _).mp hv k).mono fun _ hk h => hk ((le_max_right D E).trans_lt h)
      have hm := measurable_pairKernel A c true
      have hSchur := pairFibreSchurBound_of_energy_normalized
        (pairFibreSchurBound_energyNormalized A c true (max D E))
      simpa only [spectatorColumn, pairOnlyBlock_two_two] using
        integrable_spectator_contraction_of_weightedMarginals p (by decide) (by decide)
          (pairKernel A c true) hm (pairWeightedMarginals_of_fibreSchur p _ hm hSchur) u v hu' hv' β
    · simp [spectatorColumn, pairOnlyBlock, h₂₂, contraction]
  exact ⟨hi.prod_right_ae, hi.integral_prod_left⟩

private theorem originalMarkBlock_liftIntegrable (p : Packets x) (A : CollisionData)
    (hA : A.ratio = ratio) : CollisionLiftIntegrable p (originalMarkBlock A c) := by
  intro r s n hr hs u v β
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hi : Integrable (fun z : Shell n × (Shell r × Shell s) =>
      spectatorColumn (x := x) (originalMarkBlock A c) r s n u v β z.1 z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
    by_cases h₂₃ : (r,s) = (2,3)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₂₃
      simpa only [spectatorColumn, originalMarkBlock_two_three] using
        integrable_originalMark_spectator p A hA u v β
    by_cases h₃₂ : (r,s) = (3,2)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h₃₂
      simpa only [spectatorColumn, originalMarkBlock_three_two] using
        integrable_originalMark_adjoint_spectator p A hA u v β
    simp [spectatorColumn, originalMarkBlock, h₂₃, h₃₂, contraction]
  exact ⟨hi.prod_right_ae, hi.integral_prod_left⟩

theorem adjustedPairAndMarks_liftIntegrable (p : Packets x) (A : CollisionData)
    (hratio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) :
    CollisionLiftIntegrable p (adjustedPairAndMarksBlock A c) :=
  collisionLiftIntegrable_add (collisionLiftIntegrable_add (adjustedPairBlock_liftIntegrable p A)
    (originalMarkBlock_liftIntegrable p A hratio)) (addedMarkBlock_lift_integrable p A hRs)

theorem adjustedPairAndMarks_count_bound (p : Packets x) (A : CollisionData)
    (hratio : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) :
    CollisionLiftCountBound p (adjustedPairAndMarksBlock A c) := by
  have hp := adjustedPairBlock_liftIntegrable p A
  have ho := originalMarkBlock_liftIntegrable p A hratio
  have ha := addedMarkBlock_lift_integrable p A hRs
  exact collisionLiftCountBound_add (collisionLiftIntegrable_add hp ho) ha
    (collisionLiftCountBound_add hp ho
      (pairOnlyBlock_count_bound p _ (measurable_pairKernel A c true)
        (pairFibreSchurBound_energyNormalized A c true))
      (originalMarkBlock_count_bound p A hratio))
    (addedMarkBlock_count_bound p A hRs)

end QG.Scalar.Scattering
