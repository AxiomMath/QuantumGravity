import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreSections
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBall

/-! The closed spatial summand at each dyad. -/

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson
open scoped ENNReal FourierTransform

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ClockFibreL2 (hilbertProductFubini)
open QG.Scalar.Microscopic.ReleasedClockResolution
  (CentreL2 centreMomentum centreMomentum_ae productCentreMomentum)
open private momentumScale momentumScale_ne momentumNormalization
  from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

set_option autoImplicit false

local instance lineCentreSpaceMeasurable : MeasurableSpace completedHilbert.E := borel _
local instance lineCentreSpaceBorel : BorelSpace completedHilbert.E := ⟨rfl⟩

private def complexCentreMomentum : CentreL2 completedHilbert →L[ℂ] CentreL2 completedHilbert where
  toFun := centreMomentum
  map_add' := map_add centreMomentum
  map_smul' a g := by
    apply Lp.ext
    have hg := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      momentumScale_ne).ae (Lp.coeFn_smul a (𝓕 g : CentreL2 completedHilbert))
    filter_upwards [centreMomentum_ae (a • g), centreMomentum_ae g,
      Lp.coeFn_smul a (centreMomentum g), hg] with p h₁ h₂ h₃ h₄
    change centreMomentum (a • g) p = (a • centreMomentum g) p
    rw [h₁, h₃, Pi.smul_apply, h₂, fourier_smul, h₄, Pi.smul_apply, smul_comm]
  cont := centreMomentum.continuous

variable (μ : Measure Front.Fine)
local notation "spatial" => (μ.prod (volume : Measure Space3))
local notation "V" => Lp completedHilbert.E 2 spatial

private def productMomentum : V →L[ℂ] V :=
  let F := hilbertProductFubini (H := completedHilbert.E) (μ := μ) (ν := (volume : Measure Space3))
  F.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (complexCentreMomentum.compLpL 2 μ ∘L F.toLinearIsometry.toContinuousLinearMap)

private theorem productMomentum_eq (v : V) :
    productMomentum μ v = productCentreMomentum v := by
  unfold productMomentum productCentreMomentum
  rfl

private def momentumEvent (j : ℕ) : Set (Front.Fine × Space3) :=
  {q | q.1.1.1 = j ∧ ‖q.2‖ ≤ (r j) / 50}

private theorem momentumEvent_measurable (j : ℕ) : MeasurableSet (momentumEvent j) :=
  (measurableSet_eq_fun (measurable_fst.comp (measurable_fst.comp measurable_fst))
    measurable_const).inter
    (measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const)

private def restrictMomentum (j : ℕ) :
    V →L[ℂ] Lp completedHilbert.E 2 ((spatial).restrict (momentumEvent j)ᶜ) :=
  let R := QG.Scalar.Binding.BindingSourceBall.restrict (μ := spatial) (S := (momentumEvent j)ᶜ)
    (K := completedHilbert.E)
  (R.mkContinuous 1 fun v => by
    rw [one_mul, Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (QG.Scalar.Binding.BindingSourceBall.restrict_ae v)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
      (eLpNorm_mono_measure v Measure.restrict_le_self)) ∘L productMomentum μ

private theorem restrictMomentum_eq_zero (j : ℕ) (v : V) :
    restrictMomentum μ j v = 0 ↔ spatialMomentum μ j v := by
  have h := QG.Scalar.Binding.BindingSourceBall.restrict_ae (S := (momentumEvent j)ᶜ) (productMomentum μ v)
  change restrictMomentum μ j v =ᵐ[(spatial).restrict (momentumEvent j)ᶜ] productMomentum μ v at h
  rw [productMomentum_eq] at h
  have hz := Lp.coeFn_zero completedHilbert.E 2 ((spatial).restrict (momentumEvent j)ᶜ)
  have hzero : restrictMomentum μ j v = 0 ↔
      ∀ᵐ q ∂(spatial).restrict (momentumEvent j)ᶜ, productCentreMomentum v q = 0 := by
    constructor
    · intro hv
      rw [hv] at h
      exact h.symm.trans hz
    · intro hv
      exact Lp.ext (h.trans (EventuallyEq.trans hv hz.symm))
  rw [hzero, ae_restrict_iff' (momentumEvent_measurable j).compl, spatialMomentum]
  apply eventually_congr
  exact ae_of_all _ fun q => by
    change (q ∉ momentumEvent j → productCentreMomentum v q = 0) ↔
      (productCentreMomentum v q ≠ 0 → q ∈ momentumEvent j)
    tauto

/-- The spatial vectors whose centre momentum obeys the dyad and radius cut. -/
def spatialSpace (j : ℕ) : Submodule ℂ V :=
  (restrictMomentum μ j).ker

@[simp]
theorem mem_spatialSpace (j : ℕ) (v : V) :
    v ∈ spatialSpace μ j ↔ spatialMomentum μ j v :=
  restrictMomentum_eq_zero μ j v

theorem isClosed_spatialSpace (j : ℕ) : IsClosed (spatialSpace μ j : Set V) :=
  (restrictMomentum μ j).isClosed_ker

end QG.Scalar.Integration.RegisteredClockBlocks
