import QG.Scalar.Laboratory.Dials.DialOrderedBlocks

/-! Assemble independently smoothed radial bands on one physical one-particle space. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

private theorem radial_measurable (a b : ℝ) : MeasurableSet (dialRadialBand a b) :=
  (dialRadialBand_isOpen a b).measurableSet

private def radialPut (a b : ℝ) : dialRadialSpace a b →L[ℂ] dialScreen :=
  (dialRadialSpace a b).subtypeL.codRestrict dialScreen fun u => u.property.1

private def radialTake (a b : ℝ) : dialScreen →L[ℂ] dialRadialSpace a b :=
  (dialScreen.subtypeL.comp (dialScreenMask (radial_measurable a b))).codRestrict
    (dialRadialSpace a b) fun v => by
      refine ⟨(dialScreenMask (radial_measurable a b) v).property, ?_⟩
      filter_upwards [dialScreenMask_rep (radial_measurable a b) v] with k hk hOut
      change frameRep (dialScreenMask (radial_measurable a b) v : RealFrameAmbient) k = 0
      rwa [indicator_of_notMem hOut] at hk

private theorem radialTake_put (a b : ℝ) (v : dialRadialSpace a b) :
    radialTake a b (radialPut a b v) = v := by
  apply Subtype.ext
  apply frameRep_ext
  change frameRep (dialScreenMask (radial_measurable a b) (radialPut a b v) : RealFrameAmbient)
    =ᵐ[volume] frameRep (v : RealFrameAmbient)
  filter_upwards [dialScreenMask_rep (radial_measurable a b) (radialPut a b v), v.property.2]
    with k hk hOut
  rw [hk]
  by_cases hIn : k ∈ dialRadialBand a b
  · rw [indicator_of_mem hIn]
    rfl
  · rw [indicator_of_notMem hIn, hOut hIn]

private theorem radialTake_put_disjoint {a b c d : ℝ}
    (h : Disjoint (dialRadialBand a b) (dialRadialBand c d)) (v : dialRadialSpace c d) :
    radialTake a b (radialPut c d v) = 0 := by
  apply Subtype.ext
  apply frameRep_ext
  change frameRep (dialScreenMask (radial_measurable a b) (radialPut c d v) : RealFrameAmbient)
    =ᵐ[volume] frameRep (0 : RealFrameAmbient)
  filter_upwards [dialScreenMask_rep (radial_measurable a b) (radialPut c d v), v.property.2,
    realFrame_rep_zero] with k hk hOut hZero
  rw [hk, hZero]
  by_cases hIn : k ∈ dialRadialBand a b
  · rw [indicator_of_mem hIn]
    exact hOut fun hk' => Set.disjoint_left.mp h hIn hk'
  · rw [indicator_of_notMem hIn]
    rfl

private theorem radialPut_take (a b : ℝ) (v : dialScreen) :
    radialPut a b (radialTake a b v) = dialScreenMask (radial_measurable a b) v := rfl

variable {ι : Type*} [Fintype ι] (a b : ι → ℝ)
  (M : ∀ i, dialRadialSpace (a i) (b i) →L[ℂ] dialRadialSpace (a i) (b i))

/-- Apply the chosen local map on each original open radial band. -/
def dialRadialAssembly : dialScreen →L[ℂ] dialScreen :=
  ∑ i, (radialPut (a i) (b i)).comp ((M i).comp (radialTake (a i) (b i)))

private theorem radialAssembly_put
    (hDisj : Pairwise fun i j => Disjoint (dialRadialBand (a i) (b i)) (dialRadialBand (a j) (b j)))
    (j : ι) (v : dialRadialSpace (a j) (b j)) :
    dialRadialAssembly a b M (radialPut (a j) (b j) v) = radialPut (a j) (b j) (M j v) := by
  classical
  rw [dialRadialAssembly, sum_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ContinuousLinearMap.comp_apply, radialTake_put]
  · intro i _ hij
    simp only [ContinuousLinearMap.comp_apply, radialTake_put_disjoint (hDisj hij), map_zero]
  · simp

private theorem radialTake_assembly
    (hDisj : Pairwise fun i j => Disjoint (dialRadialBand (a i) (b i)) (dialRadialBand (a j) (b j)))
    (j : ι) (v : dialScreen) :
    radialTake (a j) (b j) (dialRadialAssembly a b M v) = M j (radialTake (a j) (b j) v) := by
  classical
  rw [dialRadialAssembly, sum_apply, map_sum]
  rw [Finset.sum_eq_single j]
  · simp only [ContinuousLinearMap.comp_apply, radialTake_put]
  · intro i _ hij
    simp only [ContinuousLinearMap.comp_apply, radialTake_put_disjoint (hDisj hij.symm)]
  · simp

/-- Pairwise disjoint bands make the finite assembled map commute with each
original one-body band mask. -/
theorem dialRadialAssembly_mask
    (hDisj : Pairwise fun i j => Disjoint (dialRadialBand (a i) (b i)) (dialRadialBand (a j) (b j)))
    (j : ι) (v : dialScreen) :
    dialRadialAssembly a b M (dialScreenMask (radial_measurable (a j) (b j)) v) =
      dialScreenMask (radial_measurable (a j) (b j)) (dialRadialAssembly a b M v) := by
  rw [← radialPut_take, ← radialPut_take, radialAssembly_put a b M hDisj,
    radialTake_assembly a b M hDisj]

end QG.Scalar.Laboratory
