import QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
import QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets

/-! From strong increments to absolute physical Dirichlet representatives
and jointly C⁴ auxiliary values at the actual entrance. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 700000
set_option synthInstance.maxSize 2048

/-- The stationary centre belongs to the same order-six Dirichlet
completion as the increments in every auxiliary slot. -/
theorem continuation_centre_auxiliary_dirichletValue
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    ∃ U : AuxiliarySlot → ScalarCompletion 6, ∀ (q : AuxiliarySlot) (x : Space3),
      dirichletValue 4 (U q) x = auxiliarySlot (A.a t) q x := by
  obtain ⟨_,_,_,_,_,hstat,_⟩ := A.lift t
  have H (q : AuxiliarySlot) : ∃ u : ScalarCompletion 6, ∀ x,
      dirichletValue 4 u x = auxiliarySlot (A.a t) q x := by
    let f := auxiliarySlot (A.a t) q
    let C := ∑ a : Orders 7, lpNorm (spatialDerivative f (List.ofFn a.2)) 2 volume
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hmem := auxiliarySlot_mem (A.a t) q
    have hbound (l : List Axis) (hl : 0 < l.length) (hlen : l.length ≤ 7) :
        MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ C := by
      refine ⟨continuation_centre_auxiliary_spatialDerivative_memLp_two A t q l hl, ?_⟩
      let a : Orders 7 := ⟨⟨l.length, by omega⟩, l.get⟩
      have he : List.ofFn a.2 = l := List.ofFn_get l
      rw [← he]
      exact Finset.single_le_sum (f := fun b : Orders 7 =>
        lpNorm (spatialDerivative f (List.ofFn b.2)) 2 volume)
        (fun _ _ => lpNorm_nonneg) (Finset.mem_univ a)
    obtain ⟨u,_,hu⟩ := exists_dirichletValue_of_spatial_jets 4 f
      (hstat.regular _ hmem).1 (hstat.dirichlet _ hmem) hC hbound
    exact ⟨u,hu⟩
  choose U hU using H
  exact ⟨U,hU⟩

/-- Adding the absolute stationary representatives to a C⁴ increment
germ gives a C⁴ representative for every full physical auxiliary value. -/
theorem continuation_auxiliary_ray_dirichlet_germ_of_increment
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    (Z : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ : ContDiffAt ℝ 4 Z 0) :
    ∃ W : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 W 0 ∧
      ∀ (s : ℝ) (q : AuxiliarySlot) (x : Space3),
        auxiliarySlot (strongRayAuxiliary (A.a t) (s,Z s)) q x = dirichletValue 4 (W s q) x := by
  obtain ⟨U,hU⟩ := continuation_centre_auxiliary_dirichletValue A t
  refine ⟨fun s => U + Z s, contDiffAt_const.add hZ, fun s q x => ?_⟩
  rw [auxiliarySlot_strongRayAuxiliary, nativeAuxiliaryIncrement_slot]
  change auxiliarySlot (A.a t) q x + dirichletValue 4 (Z s q) x =
    dirichletValue 4 (U q + Z s q) x
  rw [map_add, BoundedContinuousFunction.add_apply, hU]

/-- All eight physical auxiliary values of the strong affine germ are
jointly C⁴ on a signed time interval times the full spatial domain. -/
theorem continuation_auxiliary_ray_joint_of_increment
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    (Z : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ : ContDiffAt ℝ 4 Z 0) :
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot, ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (strongRayAuxiliary (A.a t) (p.1,Z p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨W,hW,he⟩ := continuation_auxiliary_ray_dirichlet_germ_of_increment A t Z hZ
  exact joint_auxiliary_ray_of_dirichlet_germ (le_refl 4) hW (Eventually.of_forall he)

end QG.Scalar.Geometry.Dirichlet
