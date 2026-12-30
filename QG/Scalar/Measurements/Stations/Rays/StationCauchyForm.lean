import QG.Scalar.Measurements.Stations.Rays.StationCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! Compact Cauchy data and the skew integral in the ordinary cut coordinates. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

variable {S : Finset ModeIndex} {P : Finset StationPolarIndex}

open private compactCut_regular from QG.Scalar.Measurements.Stations.Rays.StationCutWeak

def StationCauchySmooth (t : ℝ) (f p : StationCutSlot S P → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (f i) ∧ ContDiff ℝ ∞ (p i) ∧ HasCompactSupport (f i) ∧
    HasCompactSupport (p i) ∧ tsupport (f i) ⊆ Ioo 0 t ∧ tsupport (p i) ⊆ Ioo 0 t

def stationCauchyForm (t : ℝ) (f p g q : StationCutSlot S P → ℝ → ℝ) : ℝ :=
  ∑ i, ∫ r in (0:ℝ)..t, g i r * p i r - q i r * f i r

theorem StationCauchySmooth.regular {t : ℝ} {f p : StationCutSlot S P → ℝ → ℝ}
    (h : StationCauchySmooth t f p) : ∀ i, StationCutRegular t (f i) (p i) := by
  intro i
  obtain ⟨hf, hp, _, _, hs, _⟩ := h i
  exact compactCut_regular hf hp hs

theorem stationCauchyRepresentative {t : ℝ} {a : Bool} {z : StationCutList t S P}
    (h : StationCauchyTest a z) :
    ∃ f p : StationCutSlot S P → ℝ → ℝ, StationCauchySmooth t f p ∧ stationCauchyCut t a f p = z := by
  unfold StationCauchyTest StationCutTest at h
  choose f p hf hp hfc hpc hfs hps hEq using h
  refine ⟨f, p, fun i => ⟨hf i, hp i, hfc i, hpc i, hfs i, hps i⟩, ?_⟩
  exact PiLp.ext hEq

theorem stationCauchyForm_eq {t : ℝ} (ht : 0 < t) (a : Bool)
    {f p g q : StationCutSlot S P → ℝ → ℝ}
    (h : ∀ i, StationCutRegular t (f i) (p i))
    (k : ∀ i, StationCutRegular t (g i) (q i)) :
    (stationCauchyCut t a f p).form (stationCauchyCut t a g q) = stationCauchyForm t f p g q := by
  simp only [StationCutList.form, stationCauchyForm, stationCauchyCut, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact stationCutMode_form ht (order a (stationCutIndex i)) (h i) (k i)

end QG.Scalar.Measurements.Stations
