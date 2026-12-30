import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A scalar time for the free rotation on a signed interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add)
open private strongFree trialScreen from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false

private abbrev E := ↥freeSpace

/-- The spectral scalar rate along the low curve with fixed high input has
a primitive based at zero, differentiable throughout the signed interval. -/
theorem newton_band_clock (N : ℕ) {Φ : ℝ → E → ℝ}
    (hc : Continuous (fun z : E => deriv (fun e => Φ e (newtonCut N z)) (strongFree z)))
    {R : ℝ} (hR : 0 < R) {u : ℝ → Amp} {v : Amp} (hu : ∀ s, X 2 (u s)) (hv : X 2 v)
    (hU : ∀ t ∈ Ioo (-R) R, ContinuousAt (fun s => coordinates 2 (u s)) t) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ t ∈ Ioo (-R) R,
      HasDerivAt θ (deriv (fun e => Φ e (newtonCut N (newtonPoint (u t + v))))
        (strongFree (newtonPoint (u t + v)))) t := by
  let rate (s : ℝ) := deriv (fun e => Φ e (newtonCut N (newtonPoint (u s + v))))
    (strongFree (newtonPoint (u s + v)))
  have hRate (t : ℝ) (ht : t ∈ Ioo (-R) R) : ContinuousAt rate t := by
    have hCoord : ContinuousAt (fun s => coordinates 2 (u s + v)) t :=
      ((hU t ht).add continuousAt_const).congr_of_eventuallyEq
        (Eventually.of_forall fun s => coordinates_add (hu s) hv)
    exact hc.continuousAt.comp (trialScreen.continuous.continuousAt.comp hCoord)
  have hOn := continuousOn_of_forall_continuousAt hRate
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, rate s, by simp, fun t ht => ?_⟩
  have hSeg : uIcc 0 t ⊆ Ioo (-R) R := by
    intro s hs
    exact ⟨(lt_min (neg_lt_zero.mpr hR) ht.1).trans_le hs.1,
      hs.2.trans_lt (max_lt hR ht.2)⟩
  exact intervalIntegral.integral_hasDerivAt_right ((hOn.mono hSeg).intervalIntegrable)
    (hOn.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hRate t ht)

end QG.Scalar.Laboratory
