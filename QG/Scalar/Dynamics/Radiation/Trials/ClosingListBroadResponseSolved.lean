import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadResponseIntegral
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadResponseRotate

/-! The response of a solved path follows by integrating its rotating-frame derivative. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet (freeSpace x_sub)
open QG.Scalar.Laboratory (newtonPoint newton_point_eq)
open private flightTwo flightSpeed_continuous from QG.Scalar.Fields.Peierls.WaitSecondVariation
open private X_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

theorem broad_response_solved {c : Constants} {T : ℝ} {x : ℕ → Amp} {y : ℕ → ℝ → Amp}
    {grad : ℕ → Amp → Amp} {a b : ℕ → ℝ} {H : ℝ → ↥freeSpace}
    (hH : Continuous H)
    (h : ∀ᶠ n in atTop, solves 2 (grad n) (toEnergy c (x n)) (y n) (|T|+1))
    (hg : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T, X 2 (grad n (y n s)))
    (he : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      ‖flightSpeed (T-s) ((((b n)^2)⁻¹ • newtonPoint (grad n (y n s) - y n s) -
        a n • H s : ↥freeSpace) : Phase)‖ ≤ ε) :
    Tendsto (fun n =>
      coordinates 0 (toEnergy c (((b n)^2)⁻¹ • (toAmp c (y n T) - freeFlight T (x n)))) -
        a n • ∫ s in (0:ℝ)..T, flightSpeed (T-s) (H s : Phase)) atTop (𝓝 0) := by
  let scale (n : ℕ) := ((b n)^2)⁻¹
  let F (n : ℕ) (s : ℝ) := scale n • flightTwo (T-s) (coordinates 2 (y n s))
  let G (n : ℕ) (s : ℝ) :=
    scale n • flightSpeed (T-s) (coordinates 2 (grad n (y n s) - y n s))
  let profile (s : ℝ) := flightSpeed (T-s) (H s : Phase)
  have ht : |T| ≤ |T| + 1 := le_add_of_nonneg_right zero_le_one
  have h₀ : (0 : ℝ) ∈ Icc (-(|T| + 1)) (|T| + 1) :=
    abs_le.mp (by rw [abs_zero]; positivity)
  have hT : T ∈ Icc (-(|T| + 1)) (|T| + 1) := abs_le.mp ht
  have hSegment := uIcc_subset_Icc h₀ hT
  have hProfile : ContinuousOn profile (uIcc 0 T) :=
    (flightSpeed_continuous.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
      (continuous_subtype_val.comp hH).continuousOn
  have hDeriv : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (F n) (G n s) s := by
    filter_upwards [h, hg] with n hn hgn
    exact fun s hs => (broad_response_rotate hn ht hgn s hs).const_smul (scale n)
  have hError : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      ‖G n s - a n • profile s‖ ≤ ε := by
    intro ε hε
    filter_upwards [h, hg, he ε hε] with n hn hgn hError
    intro s hs
    have hDiff := x_sub (hgn s hs) (hn.2 s (hSegment hs)).1.1
    simpa only [G, profile, scale, newton_point_eq hDiff, trialStrongPoint, Submodule.coe_sub,
      Submodule.coe_smul, map_sub, map_smul] using hError s hs
  refine (broad_response_integral hProfile hDeriv hError).congr' ?_
  filter_upwards [h] with n hn
  have hx : X 2 (toEnergy c (x n)) := X_ae (hn.2 0 h₀).1.1 hn.1
  have hy : X 2 (y n T) := (hn.2 T hT).1.1
  have hEnds := broad_response_ends (T := T) hx hy hn.1 (scale n)
  simp only [F, profile, sub_self, sub_zero, hEnds]
  rfl

end QG.Scalar.Dynamics.Radiation
