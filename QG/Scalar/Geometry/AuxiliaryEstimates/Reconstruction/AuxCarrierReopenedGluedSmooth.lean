import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalSmooth
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSmoothSlab
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedDates

/-! Smoothness on the same elapsed and physical reopened development. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM
open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

/-- All-order rates at each centre make the same glued development
smooth in an open neighbourhood of every point of the signed slab. -/
theorem CarrierWholeSpaceSlab.reopened_smoothSlab_of_rate_prices
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {E F : ℝ → Development}
    {A : Space3 → ReducedComponent → HarmonicLp 1} {V : Space3 → ReducedRate → CylinderL2}
    (hF : CarrierWholeSpaceSlab c ρ E F)
    (U : ∀ o, CarrierUncutEvolution c P M Q ρ (A o) (V o))
    {u : Space3 → ℕ → ℝ → CylinderReducedState}
    (hCompare : ∀ o, CarrierUncutComparison S B (U o) (u o))
    (hReal : ∀ o j, ModeConjugateSymmetric (sourceDensity 2 (A o j)))
    (hSpatial : ∀ o (i : Axis) j l, (fun ξ => V o (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (A o j)) l)
    (hGerms : ∀ o θ p, p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) o →
      (F θ).1 =ᶠ[𝓝 p] ((U o).development θ).1 ∧
      (F θ).2 =ᶠ[𝓝 p] ((U o).development θ).2)
    (hRate : ∀ o, CarrierUncutRatePrices ρ (U o).state) :
    ∀ θ, SmoothSlab c (F θ) (Ioo (-ρ) ρ) := by
  intro θ
  have hRegular (p : Four) (hp : p.1 ∈ Ioo (-ρ) ρ) (j : ReducedComponent) (m : ℕ) :
      ContDiffAt ℝ m (carrierField (F θ) j) p := by
    have hp' : p ∈ carrierSignedSlab ρ := ⟨hp,mem_univ _⟩
    obtain ⟨hg,hφ⟩ := hGerms p.2 θ p (carrierConeRegion_own_centre hp')
    have hField : carrierField (F θ) j =ᶠ[𝓝 p] carrierField ((U p.2).development θ) j := by
      cases j with
      | inl ij => exact hg.fun_comp (fun g => g ij.1 ij.2 - flat4 ij.1 ij.2)
      | inr u => exact hφ
    have hLocal := (hCompare p.2).configuration_contDiffOn_infty
      (hReal p.2) (hSpatial p.2) (hRate p.2) θ j
    have hAt := hLocal.contDiffAt ((isOpen_carrierSignedSlab ρ).mem_nhds hp')
    rw [← CarrierUncutEvolution.field_development (U p.2) θ j] at hAt
    exact (hAt.congr_of_eventuallyEq hField).of_le (by simp)
  refine ⟨?_,fun p hp m => hRegular p hp (.inr ()) m,?_,?_⟩
  · intro p hp i j m
    simpa only [carrierField,Sum.elim_inl,sub_add_cancel] using
      (hRegular p hp (.inl (i,j)) m).add (contDiffAt_const (c := flat4 i j))
  · intro p hp
    obtain ⟨hPos,_,hAssemble,hDet,_⟩ := hF.adm θ p ⟨hp,mem_univ _⟩
    exact ⟨hAssemble.symm ▸ assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hPos.1),hPos,hDet⟩
  · intro p hp
    exact hF.equation θ p ⟨hp,mem_univ _⟩

/-- The same smooth slab after installing the offer's physical date. -/
theorem smoothSlab_carrierReopenedAtDate {c : Constants} {F : Development} {I J : Set ℝ} {t : ℝ}
    (hF : SmoothSlab c F I) (hDates : ∀ s ∈ J, s-t ∈ I) :
    SmoothSlab c (carrierReopenedAtDate t F) J := by
  have hDate (p : Four) (hp : p.1 ∈ J) : (p + (-t,0)).1 ∈ I := by
    simpa only [Prod.fst_add,sub_eq_add_neg] using hDates p.1 hp
  have hTranslate (m : ℕ) (p : Four) : ContDiffAt ℝ m (fun q : Four => q + (-t,0)) p :=
    contDiffAt_id.add contDiffAt_const
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp i j m
    exact (hF.metric (p+(-t,0)) (hDate p hp) i j m).comp p (hTranslate m p)
  · intro p hp m
    change ContDiffAt ℝ m (fun q => F.2 (q+(-t,0))) p
    exact (hF.scalar (p+(-t,0)) (hDate p hp) m).comp p (hTranslate m p)
  · intro p hp
    exact hF.signature (p+(-t,0)) (hDate p hp)
  · intro p hp
    rw [carrierReopenedAtDate_fieldEq]
    exact hF.equations (p+(-t,0)) (hDate p hp)

end QG.Scalar.Geometry.AuxiliaryPrice
