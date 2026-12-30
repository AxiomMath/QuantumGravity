import QG.Scalar.Integration.Shapes.RegisteredShapeBudget
import QG.Scalar.Integration.Shapes.RegisteredShapeMix

/-! The bounded polygon coefficient of the four transformed original
signals. The radial read and the finite sign change are made before
placing the coefficient in Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.EmissionRadial (slotWave)
open private tensorMap tensorClass tensorClass_ae shapeMeasure regroup
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private slotWave_memLp from QG.Scalar.Integration.Shapes.RegisteredShapeWave

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting}
    {μ : Measure Mat3} [IsProbabilityMeasure μ] {shape : Shape41 → Order}
    {A : Chart s μ shape} {p : Packed s}
    (M : Shapes A p) (d : Mesh s) (z : ScalarModel.BH.IdleLaw.Slot)
    (keys : ∀ j, MemLp (p.key j) 2 volume)

local notation "Coefficients" => Lp x.H.E 2 (polygonMeasure μ)

private theorem regroup_frame (μ : Measure Mat3) [IsProbabilityMeasure μ] :
    MeasurePreserving regroup (polygonMeasure μ)
      ((μ.prod (volume : Measure Space3)).prod shapeMeasure) :=
  (measurePreserving_prodAssoc μ (volume : Measure Space3) shapeMeasure).symm

private def tensor (e : PartnerFrame.Signs) (j : Fin p.n) : Residue x μ →L[ℂ] Coefficients :=
  (Lp.compMeasurePreservingₗᵢ ℂ regroup (regroup_frame μ)).toContinuousLinearMap.comp
    (tensorMap (slotWave_memLp M d z e j (keys j)))

private theorem tensor_ae (e : PartnerFrame.Signs) (j : Fin p.n) (U : Residue x μ) :
    ⇑(tensor x M d z keys e j U) =ᵐ[polygonMeasure μ]
      fun q => slotWave M d z e j q.2.2.1 q.2.2.2 • U (q.1,q.2.1) := by
  let hw := slotWave_memLp M d z e j (keys j)
  exact (Lp.coeFn_compMeasurePreserving (tensorClass hw U) (regroup_frame μ)).trans
    ((regroup_frame μ).quasiMeasurePreserving.ae_eq_comp (tensorClass_ae hw U))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : PartnerFrame.Signs → E →L[ℂ] Signal x μ)

/-- Before registration the four transformed incident maps determine
one coefficient operator on the full polygon measure at this slot. -/
def signalCoefficient : E →L[ℂ] Coefficients :=
  ∑ e, ∑ j, (tensor x M d z keys e j).comp
    (∑ b : Bool, PartnerEntry.scalarFourier e b • ((recoil x p keys j).comp (R (e.1,b))))

omit [IsProbabilityMeasure μ] in
private theorem finite_ae {ι : Type} [Fintype ι] (V : ι → Coefficients)
    (f : ι → QG.Scalar.Microscopic.PhysicalPolygonRead.Base → x.H.E) (h : ∀ i, ⇑(V i) =ᵐ[polygonMeasure μ] f i) :
    ⇑(∑ i, V i) =ᵐ[polygonMeasure μ] fun q => ∑ i, f i q := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ V, ae_all_iff.mpr h] with q hsum hq
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hq i

theorem signalCoefficient_ae (u : E) :
    ∀ᵐ q ∂polygonMeasure μ, signalCoefficient x M d z keys R u q =
      ∑ e, ∑ j, slotWave M d z e j q.2.2.1 q.2.2.2 •
        signedRecoil x p keys (fun a => R a u) e j (q.1,q.2.1) := by
  simp only [signalCoefficient, sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply]
  exact finite_ae x _ _ fun e => finite_ae x _ _ fun j =>
    tensor_ae x M d z keys e j (signedRecoil x p keys (fun a => R a u) e j)

theorem signalCoefficient_bound (positive : ∀ j, ∀ᵐ ζ ∂volume, ζ ∉ Ioi (0 : ℝ) → p.key j ζ = 0)
    (u : E) : ‖signalCoefficient x M d z keys R u‖ ^ 2 ≤ ∑ e, ‖R e u‖ ^ 2 :=
  (slotWave_sum_norm_sq_le x M d z keys positive (signedRecoil x p keys (fun a => R a u))
    _ (signalCoefficient_ae x M d z keys R u)).trans (signedRecoil_bound x p keys _)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
