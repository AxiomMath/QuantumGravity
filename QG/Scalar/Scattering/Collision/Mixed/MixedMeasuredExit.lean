import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredExitPair
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionSupport

/-! Exact ordinary and added marked Wick exits identified with column synthesis. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

set_option maxHeartbeats 1600000

namespace QG.Scalar.Scattering
open ScalarModel BoundedFibreKernel

open private spinMultiplier from QG.Scalar.Scattering.Collision.Mixed.MixedRestSpinAction
open private measurable_ordinaryMixedRestEntry_fixed from QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn
open private markedRestKernel_zero_above from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionSupport

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem mixedMeasuredExit_ordinaryCoeff (A : CollisionData) (c : Constants)
    (P : futureCone) (n : ℕ) (j : Spins (2+n)) :
    let K (z : AngularIndex × OrdinaryRestIndex n) :=
      fixedTotalMixedExitCoeff (higherOrdinaryBlock A c univ) n P z.1 z.2 j
    Measurable K ∧ ∃ D : ℝ, ∀ᵐ z ∂angularPhase.prod (ordinaryRestPhase n), ‖K z‖ ≤ D := by
  let E (z : AngularIndex × OrdinaryRestIndex n) := ordinaryMixedRestEntry A c n P z.1 (z.2.1,j)
  have he : Measurable E := (measurable_ordinaryMixedRestEntry_fixed A c n P).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const))
  obtain ⟨B, _, hB⟩ := exists_norm_ordinaryMixedRestEntry_bound n
  have hE (z : AngularIndex × OrdinaryRestIndex n) : ‖E z‖ ≤
      B * (c.vertex * invariantMass P)^(n+2) *
        (max 1 (1 + Real.log (1/(c.vertex * invariantMass P))))^((n+2)*(n+4)) :=
    hB A c P P.property z.1 (z.2.1,j)
  have hk (z : AngularIndex × OrdinaryRestIndex n) :
      fixedTotalMixedExitCoeff (higherOrdinaryBlock A c univ) n P z.1 z.2 j =
        (Real.sqrt 2 : ℂ) * spinMultiplier n P j z.2 * E z := by
    simp only [fixedTotalMixedExitCoeff, E, ordinaryMixedRestEntry, spinMultiplier, Complex.real_smul]
    ring
  simpa only [hk] using mixedMeasuredExit_boundedCoeff P n j E he hE

private theorem mixedMeasuredExit_addedCoeff (A : CollisionData) (c : Constants)
    (P : futureCone) (hA : A.Rs ≤ 1/2) (hz : c.vertex * invariantMass P < 1) (j : Spins 3) :
    let K (z : AngularIndex × OrdinaryRestIndex 1) :=
      fixedTotalMixedExitCoeff (addedMarkBlock A c) 1 P z.1 z.2 j
    Measurable K ∧ ∃ D : ℝ, ∀ᵐ z ∂angularPhase.prod (ordinaryRestPhase 1), ‖K z‖ ≤ D := by
  let E (z : AngularIndex × OrdinaryRestIndex 1) := (invariantMass P : ℂ) *
    markedRestKernel A c P z.1 (z.2.1,j)
  let lift (z : AngularIndex × OrdinaryRestIndex 1) : Four × (AngularIndex × MarkedRestIndex) :=
    (P, (z.1, (z.2.1, j)))
  have hLift : Measurable lift :=
    measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_const))
  have hkMeas : Measurable (fun z => markedRestKernel A c (lift z).1 (lift z).2.1 (lift z).2.2) :=
    (measurable_markedRestKernel A c).comp hLift
  have he : Measurable E :=
    (measurable_const : Measurable (fun _ : AngularIndex × OrdinaryRestIndex 1 =>
      ((invariantMass P : ℝ) : ℂ))).mul hkMeas
  obtain ⟨B, _, b, hB⟩ := exists_markedRestKernel_bound c
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ u v, ‖markedRestKernel A c P u v‖ ≤ D :=
    ⟨_, hB A P hA P.property hz⟩
  have hE (z : AngularIndex × OrdinaryRestIndex 1) :
      ‖E z‖ ≤ ‖(invariantMass P : ℂ)‖ * D := by
    change ‖(invariantMass P : ℂ) * markedRestKernel A c P z.1 (z.2.1,j)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hD _ _) (norm_nonneg _)
  have hk (z : AngularIndex × OrdinaryRestIndex 1) :
      fixedTotalMixedExitCoeff (addedMarkBlock A c) 1 P z.1 z.2 j =
        (Real.sqrt 2 : ℂ) * spinMultiplier 1 P j z.2 * E z := by
    have hb : addedMarkBlock A c 2 (2+1) = addedMarkKernel A c :=
      addedMarkBlock_two_three A c
    simp only [fixedTotalMixedExitCoeff, E, pow_one, spinMultiplier, hb,
      addedMarkKernel, markedRestKernel]
    ring
  simpa only [hk] using mixedMeasuredExit_boundedCoeff P 1 j E he hE

/-- The ordinary Wick crossing is the synthesis of one physical exit degree. -/
theorem fixedTotalLifted_physicalMixedOrdinary_eq_columnPair (A : CollisionData) (c : Constants)
    (n : ℕ) (P : futureCone) (u : FixedTotalOccupationSum P P.property)
    (v : RestHilbert.E)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0)
    (f : Lp ℂ 2 angularPhase) (hf : ⇑f =ᵐ[angularPhase] fixedTotalMixedAngularWave (u 0)) :
    fixedTotalLifted (higherOrdinaryBlock A c univ) P 0 n 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P P.property v)) =
    ⟪v, columnPair angularPhase (fixedTotalPhysicalOrdinaryColumnTerm A c P n) f⟫_ℂ := by
  rw [fixedTotalLifted_physicalMixedOrdinary A c n P.property u v hMixed]
  exact (mixedMeasuredExit_columnPair n v _ f
    (fixedTotalMixedExitCoeff (higherOrdinaryBlock A c univ) n P)
    (fun j => (mixedMeasuredExit_ordinaryCoeff A c P n j).1)
    (fun j => (mixedMeasuredExit_ordinaryCoeff A c P n j).2)
    (ae_inner_fixedTotalPhysicalOrdinaryColumnTerm A c P n v) hf).symm

/-- The added marked Wick crossing is the exact synthesized column, also
when its positive-mass support is closed. -/
theorem fixedTotalLifted_physicalMixedAdded_eq_columnPair (A : CollisionData) (c : Constants)
    (P : futureCone) (u : FixedTotalOccupationSum P P.property)
    (v : RestHilbert.E)
    (hMixed : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      ∀ i : Spins 2, ¬ mixedPair i → fixedTotalOccupationWave (u 0) p i = 0)
    (f : Lp ℂ 2 angularPhase) (hf : ⇑f =ᵐ[angularPhase] fixedTotalMixedAngularWave (u 0))
    (hA : A.Rs ≤ 1/2) :
    fixedTotalLifted (addedMarkBlock A c) P 0 1 0 (fixedTotalOccupationSumWave u)
      (fixedTotalOccupationSumWave (fixedTotalOccupationSumUnitary P P.property v)) =
    ⟪v, columnPair angularPhase (fixedTotalPhysicalAddedColumnTerm A c P) f⟫_ℂ := by
  rw [fixedTotalLifted_physicalMixedAdded A c P.property u v hMixed]
  by_cases hz : c.vertex * invariantMass P < 1
  · exact (mixedMeasuredExit_columnPair 1 v _ f (fixedTotalMixedExitCoeff (addedMarkBlock A c) 1 P)
      (fun j => (mixedMeasuredExit_addedCoeff A c P hA hz j).1)
      (fun j => (mixedMeasuredExit_addedCoeff A c P hA hz j).2)
      (ae_inner_fixedTotalPhysicalAddedColumnTerm A c P hA hz v) hf).symm
  · have hzero (a : AngularIndex) (z : OrdinaryRestIndex 1) (j : Spins 3) :
        fixedTotalMixedExitCoeff (addedMarkBlock A c) 1 P a z j = 0 := by
      have hk := markedRestKernel_zero_above A c P (hA.trans (by linarith)) a (z.1,j)
      have he : addedMarkBlock A c 2 3 (boostedRestPair P a.1) (restShellAt (P,z.1))
          ![sc, Sum.inl a.2] j = 0 := by
        rw [addedMarkBlock_two_three]
        exact hk
      simp only [fixedTotalMixedExitCoeff, he, mul_zero]
    have hC : fixedTotalPhysicalAddedColumnTerm A c P = 0 := by
      unfold fixedTotalPhysicalAddedColumnTerm markedPhysicalRestColumnLp
      rw [dite_eq_right (fun h => hz h.2.2)]
      exact (((fixedTotalRestColumnInclusion 1).comp (mixedRestSpinAction 1 P)).compLpₗ
        2 angularPhase).map_zero
    rw [hC]
    have hpair : columnPair angularPhase (0 : Lp RestHilbert.E 2 angularPhase) f = 0 := by
      unfold columnPair
      rw [← integral_zero (G := RestHilbert.E) (μ := angularPhase)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero RestHilbert.E 2 angularPhase] with a ha
      rw [ha, Pi.zero_apply, smul_zero]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, integral_zero, hpair, inner_zero_right]

end QG.Scalar.Scattering
