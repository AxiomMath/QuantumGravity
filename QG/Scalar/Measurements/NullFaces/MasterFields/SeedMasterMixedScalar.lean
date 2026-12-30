import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowPotentials

/-! The scalar potentials and identity frame for the mixed Cauchy system. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The physical odd and flat centrifugal potentials are smooth at positive radius. -/
theorem seedMasterMixedOdd (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (a : ℝ) :
    let D := E.realize hχ hz
    ContDiffOn ℝ ∞ (monopoleD E) D.patch ∧
      ContDiffOn ℝ ∞
        (fun p : QuotientPoint => -(a*E.fields.k p-3*(E.fields.k p-monopoleD E p))/p.2^2)
        D.patch ∧ ContDiffOn ℝ ∞ (fun p : QuotientPoint => -a/p.2^2) D.patch := by
  intro D
  have hSigned : D.patch ⊆ E.U ×ˢ E.S := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hk := E.fields.smooth.1.mono hSigned
  have hR (p : QuotientPoint) (hp : p ∈ D.patch) : p.2 ≠ 0 :=
    (show 0 < p.2 from hp.2.2).ne'
  have hd : ContDiffOn ℝ ∞ (monopoleD E) D.patch :=
    (E.fields.smooth.2.1.mono hSigned).div contDiffOn_snd hR
  have hR₂ (p : QuotientPoint) (hp : p ∈ D.patch) : p.2^2 ≠ 0 :=
    pow_ne_zero _ (hR p hp)
  exact ⟨hd,((contDiffOn_const.mul hk).sub (contDiffOn_const.mul (hk.sub hd))).neg.div
    (contDiffOn_snd.pow 2) hR₂,contDiffOn_const.div (contDiffOn_snd.pow 2) hR₂⟩

/-- Restore the centrifugal terms in the monopole and dipole remainder formulas
on the positive part of the common low chart. -/
theorem seedMasterMixedLow {E : SeedDiamondRawInputs e z τ b} (L : SeedMasterLowChart E)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    ContDiffOn ℝ ∞ (seedMonopolePotential E) L.positive ∧
      ContDiffOn ℝ ∞ (fun p : QuotientPoint => seedMasterPolarPotential E 2 p 1 1)
        L.positive := by
  obtain ⟨R₀,R₁,hR₀,hR₁,hR⟩ := L.seedMaster_lowPotentials hχ hz
  have hSub : L.positive ⊆ L.U ×ˢ L.I := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hk := E.fields.smooth.1.mono (hSub.trans L.sub)
  have hC (a : ℝ) :
      ContDiffOn ℝ ∞ (fun p : QuotientPoint => a*E.fields.k p/p.2^2) L.positive :=
    (contDiffOn_const.mul hk).div (contDiffOn_snd.pow 2)
      (fun p hp => pow_ne_zero _ (show 0 < p.2 from hp.2.2).ne')
  exact ⟨((hR₀.mono hSub).sub (hC 2)).congr (fun p hp => eq_sub_of_add_eq (hR p hp).1),
    ((hR₁.mono hSub).sub (hC 12)).congr (fun p hp => eq_sub_of_add_eq (hR p hp).2)⟩

/-- Scalar multiplication gives the literal potential action and the two
identity frames give zero connection everywhere. -/
theorem seedMasterMixedScalar {O : Set QuotientPoint} {Z : QuotientPoint → ℝ}
    (hZ : ContDiffOn ℝ ∞ Z O) (d : QuotientPoint → ℝ) :
    ∃ M P V : QuotientPoint → ℝ →L[ℝ] ℝ,
      ContDiffOn ℝ ∞ M O ∧ ContDiffOn ℝ ∞ P O ∧ ContDiffOn ℝ ∞ V O ∧
      ∀ p : QuotientPoint, ∀ w : ℝ,
        P p (M p w) = w ∧ M p (P p w) = w ∧
        ((P p).comp (angularSliceDeriv M p - (d p/2) • radialSliceDeriv M p)) w = 0 ∧
        V p w = Z p * w := by
  let I := ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun _ => I,fun _ => I,fun p => Z p • I,contDiffOn_const,contDiffOn_const,
    hZ.smul contDiffOn_const,fun p w => ⟨rfl,rfl,?_,rfl⟩⟩
  have hU : angularSliceDeriv (fun _ : QuotientPoint => I) p = 0 := deriv_const _ _
  have hR : radialSliceDeriv (fun _ : QuotientPoint => I) p = 0 := deriv_const _ _
  rw [hU,hR,smul_zero,sub_zero]
  rfl

end QG.Scalar.Laboratory
