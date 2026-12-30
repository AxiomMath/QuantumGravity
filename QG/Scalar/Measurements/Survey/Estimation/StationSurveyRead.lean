import QG.ScalarModel.Newton
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Phase" => Option (Bool × Bool × Bool)

def stationSurveyRead (c : Constants) (p q f : Test) (e : TT) (a t L : ℝ)
    (u : ℝ × (Phase → ℂ)) : Fin 4 → ℝ :=
  let scalar := (∑ i : Bool, ∑ j : Bool,
    fairSign j * (c.hbar * Complex.arg (u.2 (some (i,j,true))) -
      c.hbar * Complex.arg (u.2 (some (i,j,false))))) / 4
  let gain := 2*(c.hbar * Complex.arg (u.2 none))/(a^2*t*forcePair f e)
  ![2/(7*Real.pi*linkEnergy p p) * (a^2*(∫ y, p y^2)/2 - u.1 / L) / a^4,
    -scalar / (14*Real.pi*a^3*t*linkEnergy q p),gain^2/(32*Real.pi),gain]

theorem stationSurveyRead_regular (c : Constants) (p q f : Test) (e : TT) (a t L : ℝ) :
    Measurable (stationSurveyRead c p q f e a t L) ∧
    ∀ u : ℝ × (Phase → ℂ), (∀ i, ContinuousAt Complex.arg (u.2 i)) →
      ContinuousAt (stationSurveyRead c p q f e a t L) u := by
  constructor
  · have harg (i : Phase) : Measurable fun v : ℝ × (Phase → ℂ) => Complex.arg (v.2 i) :=
      Complex.measurable_arg.comp ((measurable_pi_apply i).comp measurable_snd)
    apply measurable_pi_iff.mpr
    intro k
    fin_cases k <;> dsimp [stationSurveyRead] <;> fun_prop
  · intro u hu
    have harg (i : Phase) : ContinuousAt (fun v : ℝ × (Phase → ℂ) => Complex.arg (v.2 i)) u :=
      ContinuousAt.comp' (x := u) (f := fun v : ℝ × (Phase → ℂ) => v.2 i) (hu i)
        (((continuous_apply i).comp continuous_snd).continuousAt)
    apply continuousAt_pi.mpr
    intro k
    fin_cases k <;> dsimp [stationSurveyRead] <;> fun_prop

end QG.Scalar.Measurements.Stations
