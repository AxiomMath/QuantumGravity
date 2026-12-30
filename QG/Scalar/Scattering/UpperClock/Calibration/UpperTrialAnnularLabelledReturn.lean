import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularFockInput
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularPairing

/-! The physical adjoint returns the exact normalized Bose extension
when the labelled output satisfies the physical spin screens. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections

/-- A screened labelled output is returned to its actual Fock wave by
the adjoint of the normalized annular restriction. -/
theorem trialAnnularFockLabelledInput_adjoint_extend {c : Constants} (x : Realized c)
    {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ)
    (g : Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q))
    (hS : ∀ᵐ k ∂(volume.restrict (trialActivePattern V (trialAnnularPattern p q))),
      ∀ (i : Spins (p+q)) (j : Fin (p+q)), Screen (k j) fun a =>
        g ((trialAnnularAppend p q).symm k)
          (fun l => Function.update i j a (l.castAdd q), fun l => Function.update i j a (l.natAdd p))) :
    let u := (trialAnnularFockLabelledInput x.F hV p q).adjoint g
    (x.F.wave (p+q) u =ᵐ[volume] trialAnnularExtend V (fun z i => g z i)) ∧
      ∀ m, p+q ≠ m → x.F.wave m u =ᵐ[volume] 0 := by
  let f := trialAnnularExtend V (fun z i => g z i)
  have hf : SymmetricSector f := by
    apply trialAnnularExtend_valid hV _ _ _ hS
    · intro i
      exact ((EuclideanSpace.proj i : EuclideanSpace ℂ (Spins p × Spins q) →L[ℂ] ℂ).continuous.measurable.comp
        (Lp.stronglyMeasurable g).measurable)
    · intro i
      exact (EuclideanSpace.proj i : EuclideanSpace ℂ (Spins p × Spins q) →L[ℂ] ℂ).comp_memLp' (Lp.memLp g)
  obtain ⟨u, hu, hzero⟩ := exists_singleOccupation x hf
  dsimp only
  suffices h : (trialAnnularFockLabelledInput x.F hV p q).adjoint g = u by
    rw [h]
    exact ⟨hu, hzero⟩
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [trialAnnularFockLabelledInput_apply, trialAnnularInput_extend_pairing hV (x.F.valid (p+q) v)]
  have hs : HasSum (fun m => if p+q = m then sectorInner (x.F.wave (p+q) v) f else 0)
      (sectorInner (x.F.wave (p+q) v) f) := by
    simpa only [eq_comm] using hasSum_ite_eq (p+q) (sectorInner (x.F.wave (p+q) v) f)
  refine hs.unique ((x.F.inner v u).congr_fun fun m => ?_)
  by_cases hm : p+q = m
  · subst m
    simpa only [ite_eq_left rfl, ite_true] using (Boson.sectorInner_congr EventuallyEq.rfl hu).symm
  · rw [ite_eq_right hm, Boson.sectorInner_congr EventuallyEq.rfl (hzero m hm)]
    simp [sectorInner]

end QG.Scalar.Scattering
