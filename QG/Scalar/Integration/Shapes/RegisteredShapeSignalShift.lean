import QG.Scalar.Integration.Shapes.RegisteredShapeSignal
import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters

/-! Spatial translation and the carrier character on the original
polygon coefficient, before placement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.SpatialInput (translate)
open RegisteredClockBlocks (lineCharacters)
open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral)
open Records.RotorFubini (ae_memLp_fibreSection)
open private guarded guarded_memLp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private keyIntegrable shapeMeasure from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private ae_guardReorder from QG.Scalar.Integration.Shapes.RegisteredShapeRecoil
open private regroup_frame from QG.Scalar.Integration.Shapes.RegisteredShapeSignal

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096

variable {c : Constants} (x : Realized c) {s : QG.ScalarModel.BH.IdleLaw.Setting}
    {μ : Measure Mat3} [IsProbabilityMeasure μ] {shape : Shape41 → Order}
    {A : Chart s μ shape} {p : Packed s}
    (M : Shapes A p) (d : Mesh s) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (keys : ∀ j, MemLp (p.key j) 2 volume)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : PartnerFrame.Signs → E →L[ℂ] Signal x μ)

/-- The radial read and finite signed synthesis preserve the residual
translation with its character at the original carrier momentum. -/
theorem signalCoefficient_shift (u v : E) (Y : Space3)
    (hShift : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four),
      R a v q = lineCharacters.val Y q.2.2 • translate x Y (R a u q)) :
    ∀ᵐ q ∂polygonMeasure μ, signalCoefficient x M d z keys R v q =
      lineCharacters.val Y q.2.1 • translate x Y (signalCoefficient x M d z keys R u q) := by
  let T (k : Space3) : x.H.E →L[ℂ] x.H.E := lineCharacters.val Y k • translate x Y
  let ν := μ.prod (volume : Measure Space3)
  have hKey (a : PartnerFrame.Signs) (j : Fin p.n) :
      ∀ᵐ q ∂ν, keyIntegral (p.key j) (fun η => guarded s (R a v) (q,η)) =
        T q.2 (keyIntegral (p.key j) (fun η => guarded s (R a u) (q,η))) := by
    have hFibre := Measure.ae_ae_of_ae_prod (ae_guardReorder μ (hShift a))
    have hSquare := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp (R a u)))
    filter_upwards [hFibre, hSquare] with q hFibre hSquare
    unfold keyIntegral
    rw [← (T q.2).integral_comp_comm (keyIntegrable ((keys j).restrict (Ioi 0)) hSquare)]
    apply integral_congr_ae
    filter_upwards [hFibre] with η hη
    change R a v (q.1,η,q.2) = T q.2 (R a u (q.1,η,q.2)) at hη
    by_cases hCut : ‖q.2‖ ≤ r s.1 ^ (3/4 : ℝ)
    · simp only [guarded, hCut, ite_true, hη, map_smul]
    · simp only [guarded, hCut, ite_false, smul_zero, map_zero]
  have hSigned : ∀ᵐ q ∂ν, ∀ e j, signedRecoil x p keys (fun a => R a v) e j q =
      T q.2 (signedRecoil x p keys (fun a => R a u) e j q) := by
    filter_upwards [signedRecoil_ae x p keys (fun a => R a v),
      signedRecoil_ae x p keys (fun a => R a u),
      ae_all_iff.mpr (fun a => ae_all_iff.mpr (hKey a))] with q hv hu hq e j
    rw [hv e j, hu e j, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, hq (e.1,a) j]
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := shapeMeasure)).comp
    (regroup_frame μ).quasiMeasurePreserving
  have hPolygon : ∀ᵐ q ∂polygonMeasure μ, ∀ e j,
      signedRecoil x p keys (fun a => R a v) e j (q.1,q.2.1) =
        T q.2.1 (signedRecoil x p keys (fun a => R a u) e j (q.1,q.2.1)) :=
    hLift.ae hSigned
  filter_upwards [signalCoefficient_ae x M d z keys R v,
    signalCoefficient_ae x M d z keys R u, hPolygon] with q hv hu hq
  change signalCoefficient x M d z keys R v q = T q.2.1 (signalCoefficient x M d z keys R u q)
  rw [hv, hu, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hq e j]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
