import QG.Scalar.Integration.Shapes.RegisteredShapeSignal
import QG.Scalar.Integration.Shapes.RegisteredShapeAction
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

/-! Scalar sign and rest rotation of the packed coefficient on a raw polygon chart. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView QG.Scalar.Binding
open QG.Canonical.BH.IdleLaw (polygonMeasure)
open QG.Canonical.EmissionRadial (slotWave)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral)
open Records.RotorFubini (ae_memLp_fibreSection)
open private carrierSign from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSymmetries
open private rotateIndex from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColumnActions
open private rotMatrix inverseRotation rotFrame_preserving
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private scalarFourier_flip recoilTurn jointTurn
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions
open private guarded guarded_memLp conj_memLp reorderRecoil_preserving
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private shapeMeasure regroup from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private slotWave_eq_zero_of_sign_ne from QG.Scalar.Integration.Shapes.RegisteredShapeBudget

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {s : ScalarModel.BH.IdleLaw.Setting}
  {μ : Measure Mat3} [IsProbabilityMeasure μ] {shape : Shape41 → Order}
  {A : Chart s μ shape} {p : Packed s}

private def rawKey (p : Packed s) (U : Signal x μ) (j : Fin p.n)
    (q : Mat3 × Space3) : x.H.E :=
  keyIntegral (p.key j) (fun η => guarded s U (q, η))

private theorem rawKey_action {U V : Signal x μ} (D : Op x.H)
    (gMap : Mat3 → Mat3) (kMap : Space3 ≃ₗᵢ[ℝ] Space3)
    (hg : MeasurePreserving gMap μ μ)
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four), V q = D (U (gMap q.1, recoilTurn kMap q.2)))
    (j : Fin p.n) (hk : MemLp (p.key j) 2 volume) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3),
      rawKey p V j q = D (rawKey p U j (gMap q.1, kMap q.2)) := by
  have hF := Measure.ae_ae_of_ae_prod ((reorderRecoil_preserving μ).quasiMeasurePreserving.ae h)
  have hSlice := ae_memLp_fibreSection (guarded_memLp (s := s) (Lp.memLp U))
  filter_upwards [hF, (hg.prod kMap.measurePreserving).quasiMeasurePreserving.ae hSlice]
    with gk hη hLp
  have hi : Integrable (fun η => conj (p.key j η) • guarded s U ((gMap gk.1, kMap gk.2), η))
      (volume.restrict (Ioi (0 : ℝ))) :=
    memLp_one_iff_integrable.mp ((conj_memLp (hk.restrict (Ioi 0))).smul hLp)
  unfold rawKey keyIntegral
  rw [← D.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hη] with η hEq
  change V (gk.1, η, gk.2) = D (U (gMap gk.1, η, kMap gk.2)) at hEq
  by_cases hc : ‖gk.2‖ ≤ r s.1 ^ (3/4 : ℝ)
  · simp only [guarded, LinearIsometryEquiv.norm_map, hc, ite_true, hEq, map_smul]
  · simp only [guarded, LinearIsometryEquiv.norm_map, hc, ite_false, smul_zero, map_zero]

omit [IsProbabilityMeasure μ] in
private theorem radial_ae_on_polygon {Q : Mat3 × Space3 → Prop}
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Space3), Q q) :
    ∀ᵐ q : QG.Scalar.Microscopic.PhysicalPolygonRead.Base ∂polygonMeasure μ, Q (q.1, q.2.1) := by
  have hRegroup : MeasurePreserving regroup (polygonMeasure μ)
      ((μ.prod (volume : Measure Space3)).prod shapeMeasure) :=
    (measurePreserving_prodAssoc μ (volume : Measure Space3) shapeMeasure).symm
  exact hRegroup.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (ν := shapeMeasure)).ae h)

variable (x) (M : Shapes A p) (d : Mesh s) (z : ScalarModel.BH.IdleLaw.Slot)
  (keys : ∀ j, MemLp (p.key j) 2 volume)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (R : PartnerFrame.Signs → E →L[ℂ] Signal x μ)

private theorem signalCoefficient_ae_radial (u : E) :
    ∀ᵐ q ∂polygonMeasure μ, signalCoefficient x M d z keys R u q =
      ∑ e : PartnerFrame.Signs, ∑ b : Bool, PartnerEntry.scalarFourier e b •
        ∑ j, slotWave M d z e j q.2.2.1 q.2.2.2 •
          rawKey p (R (e.1, b) u) j (q.1, q.2.1) := by
  have hSigned := radial_ae_on_polygon (signedRecoil_ae x p keys (fun a => R a u))
  filter_upwards [signalCoefficient_ae x M d z keys R u, hSigned] with q hq hRead
  change ∀ e j, signedRecoil x p keys (fun a => R a u) e j (q.1, q.2.1) =
    ∑ b : Bool, PartnerEntry.scalarFourier e b • rawKey p (R (e.1, b) u) j (q.1, q.2.1) at hRead
  rw [hq]
  apply Finset.sum_congr rfl
  intro e _
  simp only [hRead, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- Flipping the scalar sign of the transformed inputs induces the raw carrier sign. -/
theorem signalCoefficient_sign (u v : E)
    (h : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four),
      R a v q = x.θ.boundary.symmetry.sign (R (a.1, !a.2) u q)) :
    CoefficientSign (x := x) A (signalCoefficient x M d z keys R u)
      (signalCoefficient x M d z keys R v) := by
  let D := x.θ.boundary.symmetry.sign.toLinearIsometry.toContinuousLinearMap
  have hKeys := radial_ae_on_polygon (ae_all_iff.mpr fun a : PartnerFrame.Signs =>
    ae_all_iff.mpr fun j : Fin p.n => rawKey_action D id (LinearIsometryEquiv.refl ℝ Space3)
      (MeasurePreserving.id μ) (h a) j (keys j))
  filter_upwards [signalCoefficient_ae_radial x M d z keys R u,
    signalCoefficient_ae_radial x M d z keys R v, hKeys] with q hu hv hq
  change signalCoefficient x M d z keys R v q =
    carrierSign (A.oddShape q.2.2.2) • D (signalCoefficient x M d z keys R u q)
  change ∀ (a : PartnerFrame.Signs) (j : Fin p.n), rawKey p (R a v) j (q.1, q.2.1) =
    D (rawKey p (R (a.1, !a.2) u) j (q.1, q.2.1)) at hq
  rw [hu, hv]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp Equiv.boolNot]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.boolNot_apply, Bool.not_not, scalarFourier_flip, mul_smul, hq]
  by_cases he : A.oddShape q.2.2.2 = e.2
  · rw [he]
  · have hn : A.signs q.2.2.2 ≠ e := fun heq => he (congrArg Prod.snd heq)
    simp only [slotWave_eq_zero_of_sign_ne M d z e _ _ _ hn, zero_smul, smul_zero]

/-- An inverse rest rotation of the signals induces the same pullback on the raw coefficient. -/
theorem signalCoefficient_rotation (u v : E) (hμ : uniformFrames μ)
    (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (h : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four),
      R a v q = x.F.boost L (R a u (jointTurn (inverseRotation (vacancyLorentzRotation L hL)) q))) :
    CoefficientRotation (x := x) L hL (signalCoefficient x M d z keys R u)
      (signalCoefficient x M d z keys R v) := by
  let I := inverseRotation (vacancyLorentzRotation L hL)
  let D := (x.F.boost L).toLinearIsometry.toContinuousLinearMap
  have hKeys := radial_ae_on_polygon (ae_all_iff.mpr fun a : PartnerFrame.Signs =>
    ae_all_iff.mpr fun j : Fin p.n => rawKey_action D (fun g => rotMatrix I * g) I.val
      (rotFrame_preserving I hμ) (h a) j (keys j))
  have hRotate : MeasurePreserving (rotateIndex I) (polygonMeasure μ) (polygonMeasure μ) :=
    (rotFrame_preserving I hμ).prod (I.val.measurePreserving.prod (MeasurePreserving.id _))
  filter_upwards [hRotate.quasiMeasurePreserving.ae (signalCoefficient_ae_radial x M d z keys R u),
    signalCoefficient_ae_radial x M d z keys R v, hKeys] with q hu hv hq
  change signalCoefficient x M d z keys R v q = D (signalCoefficient x M d z keys R u (rotateIndex I q))
  rw [hv, show signalCoefficient x M d z keys R u (rotateIndex I q) = _ from hu]
  simp only [map_sum, map_smul, hq, rotateIndex]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
