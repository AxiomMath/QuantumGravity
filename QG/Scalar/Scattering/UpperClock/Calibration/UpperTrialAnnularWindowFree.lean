import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountWindow
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! Both count windows can be kept in the fixed shell while testing
decay against the original free group. -/

noncomputable section
open Filter MeasureTheory QG.Recognition
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private trialCountWindowValue trialCountWindow_bounded
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCountWindow
open private fockSectorCoordinates
  from QG.Scalar.Scattering.Radial.FockRadialAssembly

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
variable {V : Set Space3} (hV : MeasurableSet V) (f : ℝ → ℝ) (r : ℝ)
variable (hf : ∀ y, |f y| ≤ 1)

include hf in
theorem trialAnnularCountWindow_wave (n : ℕ) (v : H.E) :
    F.wave n (trialAnnularCountWindow F hV f r v) =ᵐ[volume] fun k =>
      (f (((trialActiveLegs V k).card : ℝ) / r^2) : ℂ) • F.wave n v k :=
  (trialActiveCountObservable hV).spectral_bounded (fockSectorCoordinates F)
    (trialCountWindow_bounded f r hf) n v

include hf in
theorem trialAnnularCountWindow_commutes_free (t : ℝ) :
    Commute (trialAnnularCountWindow F hV f r) (F.free t : Op H) := by
  ext v : 1
  apply wave_extensionality F
  intro n
  let W := trialAnnularCountWindow F hV f r
  filter_upwards [trialAnnularCountWindow_wave F hV f r hf n (F.free t v),
    trialAnnularCountWindow_wave F hV f r hf n v,
    fock_energy_bounded_wave F (forwardBB hbar t) n v,
    fock_energy_bounded_wave F (forwardBB hbar t) n (W v)] with k h₁ h₂ h₃ h₄
  change F.wave n (W (F.free t v)) k = F.wave n (F.free t (W v)) k
  rw [h₁]
  change _ • F.wave n (F.energy.bounded (forward hbar t) v) k =
    F.wave n (F.energy.bounded (forward hbar t) (W v)) k
  rw [h₄, h₃, h₂, smul_comm]

include hf in
theorem trialAnnularCountWindow_decayOnFree {l : Filter ℝ} (T : Op H)
    (hT : ∀ w : H.E, Tendsto (fun t => T (F.free t w)) l (𝓝 0)) (v : H.E) :
    Tendsto (fun t => trialAnnularCountWindow F hV f r
      (T (trialAnnularCountWindow F hV f r (F.free t v)))) l (𝓝 0) := by
  let W := trialAnnularCountWindow F hV f r
  have h := (W.continuous.tendsto 0).comp (hT (W v))
  rw [map_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have hc := DFunLike.congr_fun (trialAnnularCountWindow_commutes_free F hV f r hf t).eq v
  change W (F.free t v) = F.free t (W v) at hc
  change W (T (F.free t (W v))) = W (T (W (F.free t v)))
  rw [hc]

end QG.Scalar.Scattering
