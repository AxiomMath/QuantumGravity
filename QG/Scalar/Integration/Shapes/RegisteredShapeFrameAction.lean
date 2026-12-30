import QG.Canonical.BlackHoles.ClockChart
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! A bounded pointwise action on the lifted recoil field. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Canonical.BH.IdleLaw (RecoilSpace)

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

set_option autoImplicit false

variable (H : Hilbert) (μ : Measure Mat3) [IsProbabilityMeasure μ]
    (T : Mat3 × Four → Op H)

local notation "ν" => μ.prod (volume : Measure Four)

private theorem frameAction_memLp {C : ℝ} (hC : ∀ᵐ p ∂ν, ‖T p‖ ≤ C)
    (u : RecoilSpace H) (huMeas : AEStronglyMeasurable (fun p : Mat3 × Four => T p (u p.2)) ν) :
    MemLp (fun p : Mat3 × Four => T p (u p.2)) 2 ν := by
  have hp : MeasurePreserving Prod.snd ν (volume : Measure Four) := measurePreserving_snd
  have hscaled : MemLp (fun q : Four => C * ‖u q‖) 2 volume :=
    (Lp.memLp u).norm.const_mul C
  have hu : MemLp (fun p : Mat3 × Four => C * ‖u p.2‖) 2 ν :=
    hscaled.comp_measurePreserving hp
  refine hu.mono' huMeas ?_
  filter_upwards [hC] with p h
  exact (T p).le_of_opNorm_le h (u p.2)

private def frameActionValue {C : ℝ} (hC : ∀ᵐ p ∂ν, ‖T p‖ ≤ C)
    (u : RecoilSpace H) (huMeas : AEStronglyMeasurable (fun p : Mat3 × Four => T p (u p.2)) ν) :
    Lp H.E 2 ν :=
  (frameAction_memLp H μ T hC u huMeas).toLp _

private theorem frameActionValue_ae {C : ℝ} (hC : ∀ᵐ p ∂ν, ‖T p‖ ≤ C)
    (u : RecoilSpace H) (huMeas : AEStronglyMeasurable (fun p : Mat3 × Four => T p (u p.2)) ν) :
    ⇑(frameActionValue H μ T hC u huMeas) =ᵐ[ν] fun p => T p (u p.2) :=
  (frameAction_memLp H μ T hC u huMeas).coeFn_toLp

/-- Apply the bounded pointwise action to the recoil vector lifted by the second projection. -/
def frameAction (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂ν, ‖T p‖ ≤ C)
    (meas : ∀ u : RecoilSpace H, AEStronglyMeasurable (fun p : Mat3 × Four => T p (u p.2)) ν) :
    RecoilSpace H →L[ℂ] Lp H.E 2 ν :=
  let hC := (Classical.choose_spec bound).2
  let V (u : RecoilSpace H) := frameActionValue H μ T hC u (meas u)
  let hV (u : RecoilSpace H) := frameActionValue_ae H μ T hC u (meas u)
  let hp : MeasurePreserving Prod.snd ν (volume : Measure Four) := measurePreserving_snd
  LinearMap.mkContinuous
    { toFun := V
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [hV (u + v), hV u, hV v, Lp.coeFn_add (V u) (V v),
          hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v)]
          with p hadd hu hv hsum hin
        rw [hadd, hsum, Pi.add_apply, hu, hv]
        rw [show (u + v) p.2 = u p.2 + v p.2 from hin, map_add]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [hV (a • u), hV u, Lp.coeFn_smul a (V u),
          hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul a u)]
          with p hsmul hu hsum hin
        rw [RingHom.id_apply, hsmul, hsum, Pi.smul_apply, hu]
        rw [show (a • u) p.2 = a • u p.2 from hin, map_smul] }
    bound.choose fun u => by
      let W := Lp.compMeasurePreserving Prod.snd hp u
      have hW : ⇑W =ᵐ[ν] (fun p => u p.2) := Lp.coeFn_compMeasurePreserving u hp
      have hnorm : ‖V u‖ ≤ bound.choose * ‖W‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [hV u, hW, hC] with p h₁ h₂ h₃
        rw [h₁, h₂]
        exact (T p).le_of_opNorm_le h₃ (u p.2)
      exact hnorm.trans_eq (congrArg (bound.choose * ·) (Lp.norm_compMeasurePreserving u hp))

/-- The frame action is represented almost everywhere by the original pointwise operator. -/
theorem frameAction_ae (bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ p ∂ν, ‖T p‖ ≤ C)
    (meas : ∀ u : RecoilSpace H, AEStronglyMeasurable (fun p : Mat3 × Four => T p (u p.2)) ν)
    (u : RecoilSpace H) :
    ⇑(frameAction H μ T bound meas u) =ᵐ[ν] fun p => T p (u p.2) :=
  frameActionValue_ae H μ T (Classical.choose_spec bound).2 u (meas u)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
