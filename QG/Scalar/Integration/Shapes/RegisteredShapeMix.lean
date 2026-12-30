import QG.Scalar.Integration.Shapes.RegisteredShapeRecoil
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedSignedBudget

/-! The two scalar characters on the four signed recoil signals before
placement. Each packed key uses the original positive-energy integral. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (keyIntegral)
open private guarded from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis
open private scalarFourier_sum_sq from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedSignedBudget

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {c : Constants} (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting}
    {μ : Measure Mat3} [IsProbabilityMeasure μ] (p : Packed s)
    (keys : ∀ j, MemLp (p.key j) 2 volume)

local notation "Signs" => Canonical.PartnerFrame.Signs

abbrev Signal {c : Constants} (x : Realized c) (μ : Measure Mat3) :=
  Lp x.H.E 2 (μ.prod (volume : Measure Four))

abbrev Residue {c : Constants} (x : Realized c) (μ : Measure Mat3) :=
  Lp x.H.E 2 (μ.prod (volume : Measure Space3))

/-- The guarded recoil map is chosen independently of the incident data. -/
def recoil : Fin p.n → Signal x μ →L[ℂ] Residue x μ :=
  (exists_recoil x (μ := μ) p keys).choose

theorem recoil_ae (j : Fin p.n) (u : Signal x μ) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3), recoil x p keys j u q =
      keyIntegral (p.key j) (fun η => guarded s u (q,η)) :=
  (exists_recoil x (μ := μ) p keys).choose_spec.2 j u

/-- Read the two scalar characters at each spatial sign and key. -/
def signedRecoil (R : Signs → Signal x μ) (e : Signs) (j : Fin p.n) : Residue x μ :=
  ∑ b : Bool, Canonical.PartnerEntry.scalarFourier e b • recoil x p keys j (R (e.1,b))

theorem signedRecoil_bound (R : Signs → Signal x μ) :
    (∑ e, ∑ j, ‖signedRecoil x p keys R e j‖ ^ 2) ≤ ∑ e, ‖R e‖ ^ 2 := by
  calc
    _ = ∑ e, ∑ j, ‖recoil x p keys j (R e)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        scalarFourier_sum_sq a (fun b => recoil x p keys j (R (a,b)))
    _ ≤ _ := Finset.sum_le_sum fun e _ =>
      (exists_recoil x (μ := μ) p keys).choose_spec.1 (R e)

theorem signedRecoil_ae (R : Signs → Signal x μ) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3), ∀ e j, signedRecoil x p keys R e j q =
      ∑ b : Bool, Canonical.PartnerEntry.scalarFourier e b •
        keyIntegral (p.key j) (fun η => guarded s (R (e.1,b)) (q,η)) := by
  refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun j => ?_
  let U (b : Bool) := recoil x p keys j (R (e.1,b))
  let a (b : Bool) := Canonical.PartnerEntry.scalarFourier e b
  unfold signedRecoil
  rw [Fintype.sum_bool]
  filter_upwards [Lp.coeFn_add (a true • U true) (a false • U false),
    Lp.coeFn_smul (a true) (U true), Lp.coeFn_smul (a false) (U false),
    recoil_ae x p keys j (R (e.1,true)), recoil_ae x p keys j (R (e.1,false))]
    with q h h₁ h₂ h₃ h₄
  change (a true • U true + a false • U false) q = _
  rw [h, Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply, Fintype.sum_bool]
  exact congrArg₂ (· + ·) (congrArg (a true • ·) h₃) (congrArg (a false • ·) h₄)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
