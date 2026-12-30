import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryInsertionMomentum

/-! The exact stationary feed comparison before radial key synthesis. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live Opening polygonMeasure)
open scoped Classical ComplexConjugate

namespace QG.Scalar.Microscopic.PhysicalStationaryInsertionMomentum

open PhysicalPolygonRead (Base)
open PhysicalStationaryOpening (Family)
open PhysicalPackedCoefficientSynthesis
  (JointContinuation coefficient coefficient_identity recoilKey synthesis synthesis_memLp keyIntegral)
open QG.Scalar.Records.RotorFubini (ae_memLp_fibreSection)
open QG.Scalar.Binding
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity)
open PhysicalOrderedCoefficientMap (coefficientIdentity_unique)
open private reorderRecoil_preserving guarded guarded_memLp conj_memLp
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} (A : Family B) (key : Live B)
  (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key
local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- It suffices to intertwine the original Fourier-transformed continued
feed, before the radial integrals and the finite signed response.
The two continuations are tied to the original two incidents. -/
theorem coefficientMomentum_of_continuation {U : Set Space3} {v v' : x.H.E} {z : Slot}
    (R : JointContinuation G v z) (R' : JointContinuation G v' z)
    (hkey : ∀ j, MemLp ((O).packed.key j) 2 volume)
    (h : ∀ a : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      R'.transform a q = RowMomentum.cut x (residualEvent c U q.2.2) (R.transform a q)) :
    CoefficientMomentum U (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z v') := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let μ := (O).frame.μ.prod (volume : Measure Space3)
  have hK (a : PartnerFrame.Signs) (j : Fin (O).packed.n) : ∀ᵐ gk ∂μ,
      recoilKey O (R'.transform a) j gk =
        RowMomentum.cut x (residualEvent c U gk.2) (recoilKey O (R.transform a) j gk) := by
    have hF := Measure.ae_ae_of_ae_prod ((reorderRecoil_preserving (O).frame.μ).quasiMeasurePreserving.ae (h a))
    have hSlice := ae_memLp_fibreSection (guarded_memLp (s := key.val) (R.square a))
    filter_upwards [hF, hSlice] with gk hη hLp
    let Q := RowMomentum.cut x (residualEvent c U gk.2)
    let k := (O).packed.key j
    unfold recoilKey keyIntegral
    have hi : Integrable (fun η => conj (k η) • guarded key.val (R.transform a) (gk,η))
        (volume.restrict (Ioi (0 : ℝ))) :=
      memLp_one_iff_integrable.mp ((conj_memLp ((hkey j).restrict (Ioi 0))).smul hLp)
    rw [← Q.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hη] with η hη
    change R'.transform a (gk.1, η, gk.2) = Q (R.transform a (gk.1, η, gk.2)) at hη
    by_cases hguard : ‖gk.2‖ ≤ r key.val.1 ^ (3/4 : ℝ)
    · simp only [guarded, hguard, ite_true, hη, map_smul, Q, k]
    · simp only [guarded, hguard, ite_false, smul_zero, map_zero]
  rw [coefficientIdentity_unique G (registeredStationaryCoefficient_identity A key G z v)
    (coefficient_identity G R hkey),
    coefficientIdentity_unique G (registeredStationaryCoefficient_identity A key G z v')
    (coefficient_identity G R' hkey)]
  have hAll := ae_all_iff.mpr fun a => ae_all_iff.mpr (hK a)
  let ν : Measure (ℝ × QG.ScalarModel.BH.IdleLaw.Shape41) := volume.prod volume
  let regroup := (measurePreserving_prodAssoc (O).frame.μ (volume : Measure Space3) ν).symm
  have hLift := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).comp regroup.quasiMeasurePreserving
  filter_upwards [hLift.ae hAll, (synthesis_memLp O z R.square hkey).coeFn_toLp,
    (synthesis_memLp O z R'.square hkey).coeFn_toLp] with q hq hv hv'
  change (coefficient G R' hkey) q =
    RowMomentum.cut x (residualEvent c U q.2.1) ((coefficient G R hkey) q)
  rw [show (coefficient G R hkey) q = synthesis O z R.transform q from hv,
    show (coefficient G R' hkey) q = synthesis O z R'.transform q from hv']
  simp only [synthesis, map_sum, map_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun a _ => congrArg (fun u => PartnerEntry.scalarFourier e a • u) ?_
  exact Finset.sum_congr rfl fun j _ => congrArg (fun u => _ • u) (hq (e.1,a) j)

end QG.Scalar.Microscopic.PhysicalStationaryInsertionMomentum
