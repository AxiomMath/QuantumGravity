import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.RecoilTransform
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Canonical.BlackHoles.ReleasedColumn

/-! Apply the physical recoil Fourier transform without changing the original label or
completing the occupied analysis a second time. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Records.RotorFubini (productFubini ae_productFubini_coe)
open Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Microscopic.RecoilTransform (canonical)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable (H : Hilbert) (μ : Measure Front.Fine)

local notation "ν" => (volume : Measure Four)

private def fibreFourier : Lp (Lp H.E 2 ν) 2 μ →ₗᵢ[ℂ] Lp (Lp H.E 2 ν) 2 μ where
  toLinearMap := ((canonical H).fourier.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ).toLinearMap
  norm_map' v := by
    let A := (canonical H).fourier.toContinuousLinearEquiv.toContinuousLinearMap
    change ‖A.compLpL 2 μ v‖ = ‖v‖
    have h : ∀ᵐ q ∂μ, ‖A.compLpL 2 μ v q‖ = ‖v q‖ := by
      filter_upwards [A.coeFn_compLpL v] with q hq
      exact (congrArg norm hq).trans ((canonical H).fourier.norm_map (v q))
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hq => hq.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ hq => hq.ge))

/-- The original label is a spectator in the joint (age, position) transform. -/
def lineFourier : Lp H.E 2 (μ.prod ν) →ₗᵢ[ℂ] Lp H.E 2 (μ.prod ν) :=
  let C := productFubini (V := H.E) μ ν
  C.symm.toLinearIsometry.comp ((fibreFourier H μ).comp C.toLinearIsometry)

theorem lineFourier_ae (f : ReleaseIndex → H.E) (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ q ∂μ, ∀ h : MemLp (fun y : Four => f (q,y)) 2 ν,
      (fun y => lineFourier H μ (hf.toLp f) (q,y)) =ᵐ[ν] (canonical H).fourier (h.toLp _) := by
  let C := productFubini (V := H.E) μ ν
  let A := (canonical H).fourier.toContinuousLinearEquiv.toContinuousLinearMap
  let v := hf.toLp f
  have ho : C (lineFourier H μ v) = A.compLpL 2 μ (C v) := C.apply_symm_apply _
  have hout := ae_productFubini_coe (lineFourier H μ v)
  change ∀ᵐ q ∂μ, ⇑(C (lineFourier H μ v) q) =ᵐ[ν] _ at hout
  rw [ho] at hout
  filter_upwards [hout, A.coeFn_compLpL (C v), ae_productFubini_coe v,
    Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp] with q hq hu hi he h
  have eq : C v q = h.toLp _ := Lp.ext ((hi.trans he).trans h.coeFn_toLp.symm)
  rw [hu, eq] at hq
  exact hq.symm

end QG.Scalar.Integration.RegisteredClockBlocks
