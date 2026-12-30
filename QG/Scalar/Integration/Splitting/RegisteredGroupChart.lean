import QG.Boson.Removal.Modes
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialCarrier

/-! The spatial-momentum chart of a labelled active group, including all spins. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Scattering
open Canonical.CellFrame (atSpatial)
open QG.Scalar.Binding.BindingSourceFubini (productFubini ae_productFubini_coe)

set_option autoImplicit false

/-- In a fixed-total-momentum fibre all independent wave vectors and all
original spin indices keep their measures. -/
abbrev groupMeasure (k : ℕ) :=
  (volume : Measure (Shell k)).prod (Measure.count : Measure (Spins (k + 1)))

private def groupSpatialChart (c : Constants) (k : ℕ) :
    Space3 × (Shell k × Spins (k + 1)) ≃ᵐ Modes (k + 1) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((trialSpatialChart c k).prodCongr (MeasurableEquiv.refl _))

private theorem groupSpatialChart_measurePreserving (c : Constants) (k : ℕ) :
    MeasurePreserving (groupSpatialChart c k)
      ((trialSpatialMeasure c).prod (groupMeasure k)) (dm (k + 1)) := by
  let ν := (volume : Measure (Shell k))
  let σ := (Measure.count : Measure (Spins (k + 1)))
  exact ((measurePreserving_prodAssoc (trialSpatialMeasure c) ν σ).symm
    MeasurableEquiv.prodAssoc).trans
      ((trialSpatialChart_measurePreserving c k).prod (MeasurePreserving.id σ))

private def groupSpatialLp (c : Constants) (k : ℕ) :
    Lp ℂ 2 (dm (k + 1)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((trialSpatialMeasure c).prod (groupMeasure k)) := by
  let e := groupSpatialChart c k
  let he := groupSpatialChart_measurePreserving c k
  let hi := he.symm e
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) fun u => ?_
  let v := Lp.compMeasurePreserving e.symm hi u
  refine ⟨v, Lp.ext ?_⟩
  change Lp.compMeasurePreserving e he v =ᵐ[_] u
  filter_upwards [Lp.coeFn_compMeasurePreserving v he,
    he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hi)] with z h hz
  exact h.trans (hz.trans (congrArg u (e.symm_apply_apply z)))

/-- The full labelled sector as square-integrable sections over physical
total spatial momentum. This is an onto linear isometry. -/
def groupChart (c : Constants) (k : ℕ) :
    Lp ℂ 2 (dm (k + 1)) ≃ₗᵢ[ℂ]
      Lp (Lp ℂ 2 (groupMeasure k)) 2 (trialSpatialMeasure c) := by
  letI : IsSeparable (groupMeasure k) := isSeparable_of_sigmaFinite _
  exact (groupSpatialLp c k).trans (productFubini (trialSpatialMeasure c) (groupMeasure k))

/-- The section representative uses the original labelled coefficient at
the uniquely recovered momenta, with the spin label untouched. -/
theorem groupChart_ae (c : Constants) (k : ℕ) (u : Lp ℂ 2 (dm (k + 1))) :
    ∀ᵐ P ∂trialSpatialMeasure c, ∀ᵐ z ∂groupMeasure k,
      groupChart c k u P z = u (atSpatial c P z.1, z.2) := by
  let : IsSeparable (groupMeasure k) := isSeparable_of_sigmaFinite _
  have h : groupSpatialLp c k u =ᵐ[(trialSpatialMeasure c).prod (groupMeasure k)]
      fun p => u (atSpatial c p.1 p.2.1, p.2.2) :=
    Lp.coeFn_compMeasurePreserving u (groupSpatialChart_measurePreserving c k)
  filter_upwards [ae_productFubini_coe (groupSpatialLp c k u),
    Measure.ae_ae_eq_curry_of_prod h] with P hF hP
  exact hF.trans hP

private theorem groupZero_ae {P : Shell 0 × Spins 1 → Prop}
    (h : ∀ᵐ z ∂groupMeasure 0, P z) (a : Spins 1) : P (0, a) := by
  have h' := Measure.ae_ae_of_ae_prod h
  rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at h'
  exact (Measure.ae_count_iff.mp h') a

/-- With one active leg, fixed total spatial momentum fixes the only wave
vector. The remaining fibre is finite-dimensional because only spin varies. -/
theorem groupMeasure_zero_finiteDimensional :
    FiniteDimensional ℂ (Lp ℂ 2 (groupMeasure 0)) := by
  let ev : Lp ℂ 2 (groupMeasure 0) →ₗ[ℂ] (Spins 1 → ℂ) :=
    { toFun := fun u a => u (0, a)
      map_add' := fun u v => funext fun a => groupZero_ae (Lp.coeFn_add u v) a
      map_smul' := fun r u => funext fun a => groupZero_ae (Lp.coeFn_smul r u) a }
  apply FiniteDimensional.of_injective ev
  intro u v huv
  apply Lp.ext
  exact .of_forall fun ⟨q, a⟩ => by
    have hq : q = (0 : Shell 0) := Subsingleton.elim _ _
    subst q
    exact congrFun huv a

end QG.Scalar.Integration.RegisteredSplitting
