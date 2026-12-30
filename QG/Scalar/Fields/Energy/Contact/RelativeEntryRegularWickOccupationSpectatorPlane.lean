import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationPlane
import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairSpectators

/-! The momentum-plane equality integrates over the untruncated spectator. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

/-- The exact Fourier comparison retains every spectator coordinate. The
single-removal profile is required to be integrable at almost every
spectator and square integrable jointly, as is its position transform. -/
theorem relativeEntry_wickOccupation_spectatorPlane {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ]
    {K : Modes 2 → ℂ} {u : Modes 2 × X → ℂ}
    (hK : MemLp K 2 (dm 2)) (hu : MemLp u 2 ((dm 2).prod μ))
    {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => K (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖K (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2)
    {g : X × Space3 → ℂ} (hg₁ : ∀ᵐ x ∂μ, Integrable (fun P => g (x,P)))
    (hg₂ : MemLp g 2 (μ.prod volume))
    (hgF : MemLp (fun p : X × Space3 => regularRemovedFourier (fun P => g (p.1,P)) p.2)
      2 (μ.prod volume)) :
    (∫ b, ∫ x, conj (regularPairPosition K (fun a => u (a,x)) b) *
      regularRemovedFourier (fun P => g (x,P)) b ∂μ) =
      ((2 * Real.pi)^3 : ℝ) * ∫ x, ∫ p : Space3 × RegularPairFibre,
        conj (K (regularPairChart p) * u (regularPairChart p,x)) * g (x,p.1)
          ∂volume.prod regularPairFibreMeasure ∂μ := by
  let l (a : X × Space3) := regularPairPosition K (fun p => u (p,a.1)) a.2
  let r (a : X × Space3) := regularRemovedFourier (fun P => g (a.1,P)) a.2
  have hInt : Integrable (fun p => conj (l p) * r p) (μ.prod volume) :=
    ((regularPairPosition_spectators_sq hK hu hC hKrow).1.star).integrable_mul hgF
  change (∫ b, ∫ x, conj (l (x,b)) * r (x,b) ∂μ) = _
  rw [← integral_prod_symm _ hInt, integral_prod _ hInt, ← integral_const_mul]
  have hU := hu.comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := dm 2))
  have hURows : ∀ᵐ x ∂μ, MemLp (fun a => u (a,x)) 2 (dm 2) := by
    filter_upwards [hU.aestronglyMeasurable.prodMk_left,
      (hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hx hi
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hi
  have hgRows : ∀ᵐ x ∂μ, MemLp (fun P => g (x,P)) 2 volume := by
    filter_upwards [hg₂.aestronglyMeasurable.prodMk_left,
      (hg₂.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hx hi
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hi
  apply integral_congr_ae
  filter_upwards [hURows, hg₁, hgRows] with x hux hgx₁ hgx₂
  exact relativeEntry_wickOccupation_removedPlane hK hux hC hKrow hgx₁ hgx₂

end QG.Scalar.Fields
