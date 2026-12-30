import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private boundedReal_dist from QG.Scalar.Geometry.Flow.StrongTransport
open private bounded_inverse_continuousOn from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open scoped Topology
variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b : ℝ}
  {H : Harmonics} {P : Prior e χ b H}
theorem stationPrior_inversePath (hF : QG.Scalar.Integration.PilotBounds F e S) (θ : P.box)
    {t : ℝ} (ht : t ∈ Ioo 0 P.time) (f : ℝ → Amp) (hf : ∀ᶠ s in 𝓝 t, Amplitude (f s))
    (hs : SmoothEnergy (toEnergy c (f t))) {u : Amp} (hu : Amplitude u)
    (hd : HasDerivAt (fun s => ampLp (f s)) (ampLp u) t) :
    let z := P.z θ.val
    let R := fun s => S [(z,s)]
    let G := toAmp c (vectorField (F.gradient.linearization (F.flow (energyData c z) t)
      (toEnergy c (f t))))
    HasDerivAt (fun s => ampLp ((R s).inverse (f s))) (ampLp ((R t).inverse (u - G))) t := by
  intro z R G
  have hft : Amplitude (f t) := hf.self_of_nhds
  have hG : Amplitude G :=
    amplitude_velocity c (F.gradient.linearization_X (F.flow (energyData c z) t) (toEnergy c (f t)))
  have hRealLp (r : ℝ) {a : Amp} (ha : Amplitude a) : ampLp (r • a) = r • ampLp a := by
    rw [real_smul_amp, ampLp_smul _ ha]
    rfl
  have hOffset : Tendsto (fun s : ℝ => t+s) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    have hCont : Continuous (fun s : ℝ => t+s) := by fun_prop
    simpa only [add_zero] using (hCont.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hNear : ∀ᶠ s in 𝓝[≠] (0:ℝ), Amplitude (f (t+s)) := hOffset.eventually hf
  let q (s : ℝ) := s⁻¹ • (f (t+s) - f t)
  have hQamp (s : ℝ) (hs : Amplitude (f (t+s))) : Amplitude (q s) :=
    amplitudeReal _ (amplitude_sub hs hft)
  have hQ : Tendsto (fun s => ampLp (q s)) (𝓝[≠] (0:ℝ)) (𝓝 (ampLp u)) := by
    apply hd.tendsto_slope_zero.congr'
    filter_upwards [hNear] with s hs
    rw [show q s = s⁻¹ • (f (t+s) - f t) from rfl,
      hRealLp _ (amplitude_sub hs hft), ampLp_sub hs hft]
  obtain ⟨K, hK, hRegistered⟩ := stationPrior_transport hF
  have hBounds (s : ℝ) (hs : s ∈ Icc 0 P.time) : TangentBound K (R s) :=
    ((hRegistered θ).1 s hs).1
  have hInterval : Icc (0:ℝ) P.time ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hContinuous : ContinuousOn (fun s => ampLp ((R s).inverse u)) (Icc 0 P.time) :=
    bounded_inverse_continuousOn hK hBounds (hRegistered θ).2 (fun _ => hu) continuousOn_const
  have hFixed : Tendsto (fun s => ampLp ((R (t+s)).inverse u)) (𝓝[≠] (0:ℝ))
      (𝓝 (ampLp ((R t).inverse u))) :=
    ((hContinuous.continuousAt hInterval).tendsto.comp hOffset)
  have hTransport : Tendsto (fun s => ampLp ((R (t+s)).inverse (q s))) (𝓝[≠] (0:ℝ))
      (𝓝 (ampLp ((R t).inverse u))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hBound : Tendsto (fun s => K * dist (ampLp (q s)) (ampLp u) +
        dist (ampLp ((R (t+s)).inverse u)) (ampLp ((R t).inverse u))) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((tendsto_iff_dist_tendsto_zero.mp hQ).const_mul K).add
        (tendsto_iff_dist_tendsto_zero.mp hFixed)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBound
    filter_upwards [hOffset.eventually hInterval, hNear] with s hs hfs
    have hLipschitz := boundedReal_dist (R (t+s)).continuous.2
      (fun a ha => ((hBounds (t+s) hs).2 a ha).2) (hQamp s hfs) hu
    exact (dist_triangle _ (ampLp ((R (t+s)).inverse u)) _).trans (add_le_add hLipschitz le_rfl)
  have hFrozen := l2_tendsto_ampLp (stationPrior_derivative hF θ ht hft hs)
  have hDerivative :
      ampLp ((R t).inverse (u-G)) =
        ampLp ((R t).inverse u) + ampLp (stationInverseVelocity F (energyData c z) R t (f t)) := by
    change _ = ampLp ((R t).inverse u) + ampLp (-((R t).inverse G))
    have hU := mapValid (R t).continuous.2 hu
    have hRG := mapValid (R t).continuous.2 hG
    rw [ampLp_neg hRG, ← sub_eq_add_neg, ← ampLp_sub hU hRG]
    exact ampLp_congr (mapValid (R t).continuous.2 (amplitude_sub hu hG)) (amplitude_sub hU hRG)
      (mapSub (R t).continuous.2 hu hG)
  rw [hDerivative, hasDerivAt_iff_tendsto_slope_zero]
  apply (hTransport.add hFrozen).congr'
  filter_upwards [hNear] with s hfs
  let A := (R (t+s)).inverse
  have hA : BoundedReal A := (R (t+s)).continuous.2
  have hc := mapValid hA hfs
  have ha := mapValid hA hft
  have hb := mapValid (R t).continuous.2 hft
  have hScale : A (q s) =ᵐ[volume] s⁻¹ • A (f (t+s) - f t) := by
    simpa [q] using mapRealSum hA (Finset.univ : Finset Unit) (fun _ => s⁻¹)
      (u := fun _ => f (t+s) - f t) (fun _ _ => amplitude_sub hfs hft)
  have hChange : ampLp (A (q s)) =
      s⁻¹ • (ampLp (A (f (t+s))) - ampLp (A (f t))) := by
    rw [← ampLp_sub hc ha, ← hRealLp _ (amplitude_sub hc ha)]
    exact ampLp_congr (mapValid hA (hQamp s hfs)) (amplitudeReal _ (amplitude_sub hc ha))
      (hScale.trans ((mapSub hA hfs hft).const_smul s⁻¹))
  change ampLp (A (q s)) + ampLp (s⁻¹ • (A (f t) - (R t).inverse (f t))) =
    s⁻¹ • (ampLp (A (f (t+s))) - ampLp ((R t).inverse (f t)))
  rw [hChange, hRealLp _ (amplitude_sub ha hb), ampLp_sub ha hb, ← smul_add, sub_add_sub_cancel]

end QG.Scalar.Measurements.Stations
