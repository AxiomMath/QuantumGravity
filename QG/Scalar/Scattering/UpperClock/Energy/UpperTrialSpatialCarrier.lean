import QG.Scalar.Scattering.Reserves.ReserveSpatialFibre
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Hilbert carriers at fixed physical total spatial momentum. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.CellFrame (atSpatial)
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

/-- The base measure after replacing the last wave vector by physical
momentum. The remaining wave vectors still use unscaled Lebesgue measure. -/
def trialSpatialMeasure (c : Constants) : Measure Space3 :=
  ENNReal.ofReal ((c.hbar ^ 3)⁻¹) • volume

instance (c : Constants) : SFinite (trialSpatialMeasure c) := by
  unfold trialSpatialMeasure
  infer_instance

/-- The last momentum is recovered exactly from the base and the
remaining legs, including when the total is zero. -/
def trialSpatialChart (c : Constants) (n : ℕ) : Space3 × Shell n ≃ᵐ Shell (n+1) where
  toFun z := atSpatial c z.1 z.2
  invFun z := ((total (c.hbar • z)).2, fun i => z i.castSucc)
  left_inv z := by
    dsimp
    rw [total_atSpatial c z.1 z.2, atSpatial_eq_snoc]
    simp
  right_inv z := by
    dsimp
    rw [atSpatial_eq_snoc]
    funext i
    refine Fin.lastCases ?_ (fun j => by simp) i
    have hv : (total (c.hbar • z)).2 = c.hbar • ∑ j, z j := by
      simp only [total, Prod.snd_sum, nullVec, Pi.smul_apply, Finset.smul_sum]
    rw [Fin.snoc_last, hv, inv_smul_smul₀ c.quantum.ne', Fin.sum_univ_castSucc, add_sub_cancel_left]
  measurable_toFun := measurable_atSpatial c n
  measurable_invFun := by
    have hm : Measurable (fun z : Shell (n+1) => (total (c.hbar • z)).2) := by
      simp only [total, Prod.snd_sum, nullVec, Pi.smul_apply]
      exact Finset.measurable_sum _ fun i _ =>
        (measurable_const_smul _).comp (measurable_pi_apply i)
    exact hm.prodMk (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.castSucc))

theorem trialSpatialChart_measurePreserving (c : Constants) (n : ℕ) :
    MeasurePreserving (trialSpatialChart c n)
      ((trialSpatialMeasure c).prod (volume : Measure (Shell n))) volume := by
  refine ⟨(trialSpatialChart c n).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (trialSpatialChart c n).measurable hs]
  let f := s.indicator (fun _ : Shell (n+1) => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have h := lintegral_atSpatial c n hf
  change (∫⁻ z, f z) = _ at h
  rw [show (∫⁻ z, f z) = volume s by simp [f, lintegral_indicator hs]] at h
  rw [h, trialSpatialMeasure, prod_smul_left, Measure.smul_apply, smul_eq_mul]
  congr 1
  have hcomp : (fun z : Space3 × Shell n => f (trialSpatialChart c n z)) =
      (trialSpatialChart c n ⁻¹' s).indicator 1 := by
    funext z
    by_cases hz : trialSpatialChart c n z ∈ s
    · have hz' : z ∈ trialSpatialChart c n ⁻¹' s := hz
      rw [Set.indicator_of_mem hz', show f (trialSpatialChart c n z) = 1 from Set.indicator_of_mem hz _]
      rfl
    · have hz' : z ∉ trialSpatialChart c n ⁻¹' s := hz
      rw [Set.indicator_of_notMem hz', show f (trialSpatialChart c n z) = 0 from Set.indicator_of_notMem hz _]
  rw [← lintegral_indicator_one ((trialSpatialChart c n).measurable hs), ← hcomp]
  exact lintegral_prod _ (hf.comp (trialSpatialChart c n).measurable).aemeasurable

/-- Onto isometry from a Cartesian occupation to its momentum fibres. -/
def trialSpatialLp (c : Constants) (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Shell (n+1))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((trialSpatialMeasure c).prod (volume : Measure (Shell n))) := by
  let e := trialSpatialChart c n
  let hf := trialSpatialChart_measurePreserving c n
  let hi := hf.symm e
  let forward := Lp.compMeasurePreservingₗᵢ ℂ e hf (E := ℂ) (p := 2)
  let inverse := Lp.compMeasurePreservingₗ ℂ e.symm hi (E := ℂ) (p := 2)
  refine { forward with invFun := inverse, left_inv := ?_, right_inv := ?_ }
  · intro u
    apply Lp.ext
    change Lp.compMeasurePreserving e.symm hi (Lp.compMeasurePreserving e hf u) =ᵐ[volume] u
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e hf u) hi,
      hi.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hf)] with x h₁ h₂
    exact h₁.trans (h₂.trans (congrArg u (e.apply_symm_apply x)))
  · intro u
    apply Lp.ext
    change Lp.compMeasurePreserving e hf (Lp.compMeasurePreserving e.symm hi u) =ᵐ[_] u
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm hi u) hf,
      hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hi)] with x h₁ h₂
    exact h₁.trans (h₂.trans (congrArg u (e.symm_apply_apply x)))

theorem trialSpatialLp_ae_eq (c : Constants) (n : ℕ)
    (u : Lp ℂ 2 (volume : Measure (Shell (n+1)))) :
    trialSpatialLp c n u =ᵐ[((trialSpatialMeasure c).prod (volume : Measure (Shell n)))]
      fun z => u (atSpatial c z.1 z.2) :=
  Lp.coeFn_compMeasurePreserving u (trialSpatialChart_measurePreserving c n)

end QG.Scalar.Scattering
