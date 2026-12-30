import QG.Scalar.Integration.Shapes.RegisteredShapeSectionKernel
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! The complementary recoil coefficients from the original finite section
read. The order of variables here is the original label, then age and centre. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Records.RotorFubini (productFubini ae_productFubini_coe)
open private norm_toLp_sq from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedRadialBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

variable {c : Constants} {x : Realized c} {n : ℕ} {μ : Measure Front.Fine}
  [SFinite μ] [IsSeparable μ]
  (R : Split x.H x.H x.H) (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "Q" => (volume : Measure Four)
local notation "release" => μ.prod Q

/-- Keep the whole labelled spectator at each recoil point. -/
def recoilSections (H : Hilbert) (μ : Measure Front.Fine) [SFinite μ] [IsSeparable μ] :
    Lp H.E 2 (μ.prod Q) →ₗᵢ[ℂ] Lp (Lp H.E 2 μ) 2 Q :=
  (productFubini Q μ).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap)

theorem recoilSections_ae (u : Lp x.H.E 2 release) :
    ∀ᵐ q ∂Q, ⇑(recoilSections x.H μ u q) =ᵐ[μ] fun l => u (l,q) := by
  let h := Measure.measurePreserving_swap (μ := Q) (ν := μ)
  let v := Lp.compMeasurePreserving Prod.swap h u
  filter_upwards [ae_productFubini_coe v,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_compMeasurePreserving u h)] with q hc hv
  exact hc.trans hv

/-- Take the adjoint of the finite labelled ket, leaving the full
right leg in the same recoil space. -/
def sectionOld (i : Fin n) : Lp x.H.E 2 release →L[ℂ] RecoilSpace x.H :=
  ((sectionKernel R rows i).toContinuousLinearMap.adjoint.compLpL 2 Q).comp
    (recoilSections x.H μ).toContinuousLinearMap

theorem sectionOld_ae (i : Fin n) (u : Lp x.H.E 2 release) :
    ∀ᵐ q ∂Q, sectionOld R rows i u q =
      (sectionKernel R rows i).toContinuousLinearMap.adjoint (recoilSections x.H μ u q) :=
  (sectionKernel R rows i).toContinuousLinearMap.adjoint.coeFn_compLpL _

/-- The entire list of section reads spends at most one input norm,
with no factor for the orientation dimension. -/
theorem sectionOld_budget (u : Lp x.H.E 2 release) :
    (∑ i, ‖sectionOld R rows i u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let v := recoilSections x.H μ u
  let a i := sectionOld R rows i u
  have ha (i : Fin n) : Integrable (fun q => ‖a i q‖ ^ 2) Q :=
    (Lp.memLp (a i)).integrable_norm_pow (by decide)
  calc
    _ = ∫ q, ∑ i, ‖a i q‖ ^ 2 ∂Q := by
      rw [integral_finsetSum _ (fun i _ => ha i)]
      exact Finset.sum_congr rfl fun i _ => by
        simpa only [Lp.toLp_coeFn] using (norm_toLp_sq (Lp.memLp (a i)))
    _ ≤ ∫ q, ‖v q‖ ^ 2 ∂Q := by
      apply integral_mono_ae (integrable_finsetSum _ fun i _ => ha i)
        ((Lp.memLp v).integrable_norm_pow (by decide))
      filter_upwards [ae_all_iff.mpr (fun i => sectionOld_ae R rows i u)] with q hq
      simp only [a, hq]
      exact sectionKernel_adjoint_sq_le R rows (v q)
    _ = _ := by
      rw [← (recoilSections x.H μ).norm_map u]
      simpa only [Lp.toLp_coeFn] using (norm_toLp_sq (Lp.memLp v)).symm

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
