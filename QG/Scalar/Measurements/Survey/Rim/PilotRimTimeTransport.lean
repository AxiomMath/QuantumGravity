import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open private tangent_inverse_agrees from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open QG.Scalar.Fields
open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private boundedReal_dist from QG.Scalar.Geometry.Flow.StrongTransport
open private bounded_inverse_continuousOn from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof
open scoped Topology

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {χ : Test} {b : ℝ}
  {H : Harmonics} {P : Prior e χ b H}

theorem pilotRimTime_transport (hF : QG.Scalar.Integration.PilotBounds F e S) :
    ∃ B ≥ 1, ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H} (θ : P.box),
      Canonical.Regular e [(P.z θ.val,-P.time)] →
      let z := P.z θ.val
      let R := fun t => S [(z,t)]
      (∀ t ∈ Icc (-P.time) P.time, TangentBound B (R t) ∧
        ∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
          toAmp c (F.tangent (energyData c z) v t)) ∧
      ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc (-P.time) P.time) := by
  obtain ⟨B,hB,h⟩ := hF.singletons
  refine ⟨B,hB,?_⟩
  intro χ b H P θ hRegular z R
  obtain ⟨Upos,hUpos,hcpos⟩ := h (stationPrior_regular θ)
  obtain ⟨Uneg,hUneg,hcneg⟩ := h hRegular
  have hTime := P.future.1.le
  have hNeg := neg_nonpos.mpr hTime
  rw [uIcc_of_le hTime] at hUpos hcpos
  rw [uIcc_of_ge hNeg] at hUneg hcneg
  rw [← Icc_union_Icc_eq_Icc hNeg hTime]
  refine ⟨fun t ht => ?_, fun a ha => (continuousOn_union_iff_of_isClosed
    isClosed_Icc isClosed_Icc).mpr ⟨hcneg a ha, hcpos a ha⟩⟩
  have hPair : ∃ U : Tangent, TangentBound B U ∧
      (∀ a, Amplitude a → (R t).direct a =ᵐ[volume] U.direct a) ∧
      (∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c z) v t)) := by
    rcases ht with ht | ht
    · exact ⟨Uneg t, hUneg t ht⟩
    · exact ⟨Upos t, hUpos t ht⟩
  obtain ⟨U,hBound,hDirect,hMatched⟩ := hPair
  refine ⟨⟨hB,fun f hf => ?_⟩,hMatched⟩
  have hInv := tangent_inverse_agrees (fun z => hDirect _ (amplitude_valid c.quantum z)) hf
  exact ⟨(normCongr (hDirect f hf)).le.trans (hBound.2 f hf).1,
    (normCongr hInv).le.trans (hBound.2 f hf).2⟩

variable {K T l r B : ℝ} {y : Amp} {R : ℝ → Tangent}

/-- The full-interval strong derivative, expressed on the amplitude Hilbert space. -/
theorem pilotRimTime_fixedDerivative (I : F.TangentInterval K y T) (hl : -T ≤ l) (hr : r ≤ T)
    (hB : 1 ≤ B) (bounds : ∀ t ∈ Icc l r, TangentBound B (R t))
    (matched : ∀ t ∈ Icc l r, ∀ v, AmpCore c v →
      (R t).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent y v t))
    (strong : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc l r))
    {t : ℝ} (ht : t ∈ Ioo l r) {f : Amp} (hf : Amplitude f) (hs : SmoothEnergy (toEnergy c f)) :
    HasDerivAt (fun s => ampLp ((R s).inverse f)) (ampLp (stationInverseVelocity F y R t f)) t := by
  have h := stationInverse_derivative I hl hr R hB bounds matched strong ht hf hs
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (l2_tendsto_ampLp h).congr' (Eventually.of_forall fun s => ?_)
  have hu := mapValid (R (t+s)).continuous.2 hf
  have hw := mapValid (R t).continuous.2 hf
  change ampLp (s⁻¹ • ((R (t+s)).inverse f - (R t).inverse f)) =
    s⁻¹ • (ampLp ((R (t+s)).inverse f) - ampLp ((R t).inverse f))
  rw [real_smul_amp, ampLp_smul _ (amplitude_sub hu hw), ampLp_sub hu hw]
  rfl

theorem pilotRimTime_inversePath (I : F.TangentInterval K y T) (hl : -T ≤ l) (hr : r ≤ T)
    (hB : 1 ≤ B) (bounds : ∀ t ∈ Icc l r, TangentBound B (R t))
    (matched : ∀ t ∈ Icc l r, ∀ v, AmpCore c v →
      (R t).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent y v t))
    (strong : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc l r))
    {t : ℝ} (ht : t ∈ Ioo l r) (f : ℝ → Amp) (hf : ∀ᶠ s in 𝓝 t, Amplitude (f s))
    (hs : SmoothEnergy (toEnergy c (f t))) {u : Amp} (hu : Amplitude u)
    (hd : HasDerivAt (fun s => ampLp (f s)) (ampLp u) t) :
    let G := toAmp c (vectorField (F.gradient.linearization (F.flow y t) (toEnergy c (f t))))
    HasDerivAt (fun s => ampLp ((R s).inverse (f s))) (ampLp ((R t).inverse (u - G))) t := by
  intro G
  have hft : Amplitude (f t) := hf.self_of_nhds
  have hG : Amplitude G :=
    amplitude_velocity c (F.gradient.linearization_X (F.flow y t) (toEnergy c (f t)))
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
  have hInterval : Icc l r ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hContinuous : ContinuousOn (fun s => ampLp ((R s).inverse u)) (Icc l r) :=
    bounded_inverse_continuousOn hB bounds strong (fun _ => hu) continuousOn_const
  have hFixed : Tendsto (fun s => ampLp ((R (t+s)).inverse u)) (𝓝[≠] (0:ℝ))
      (𝓝 (ampLp ((R t).inverse u))) :=
    ((hContinuous.continuousAt hInterval).tendsto.comp hOffset)
  have hTransport : Tendsto (fun s => ampLp ((R (t+s)).inverse (q s))) (𝓝[≠] (0:ℝ))
      (𝓝 (ampLp ((R t).inverse u))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hBound : Tendsto (fun s => B * dist (ampLp (q s)) (ampLp u) +
        dist (ampLp ((R (t+s)).inverse u)) (ampLp ((R t).inverse u))) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((tendsto_iff_dist_tendsto_zero.mp hQ).const_mul B).add
        (tendsto_iff_dist_tendsto_zero.mp hFixed)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBound
    filter_upwards [hOffset.eventually hInterval, hNear] with s hs hfs
    have hLipschitz := boundedReal_dist (R (t+s)).continuous.2
      (fun a ha => ((bounds (t+s) hs).2 a ha).2) (hQamp s hfs) hu
    exact (dist_triangle _ (ampLp ((R (t+s)).inverse u)) _).trans (add_le_add hLipschitz le_rfl)
  have hFrozen := (pilotRimTime_fixedDerivative I hl hr hB bounds matched strong ht hft hs).tendsto_slope_zero
  have hDerivative :
      ampLp ((R t).inverse (u-G)) =
        ampLp ((R t).inverse u) + ampLp (stationInverseVelocity F y R t (f t)) := by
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
  have hScale : A (q s) =ᵐ[volume] s⁻¹ • A (f (t+s) - f t) := by
    simpa [q] using mapRealSum hA (Finset.univ : Finset Unit) (fun _ => s⁻¹)
      (u := fun _ => f (t+s) - f t) (fun _ _ => amplitude_sub hfs hft)
  have hChange : ampLp (A (q s)) =
      s⁻¹ • (ampLp (A (f (t+s))) - ampLp (A (f t))) := by
    rw [← ampLp_sub hc ha, ← hRealLp _ (amplitude_sub hc ha)]
    exact ampLp_congr (mapValid hA (hQamp s hfs)) (amplitudeReal _ (amplitude_sub hc ha))
      (hScale.trans ((mapSub hA hfs hft).const_smul s⁻¹))
  change ampLp (A (q s)) + s⁻¹ • (ampLp (A (f t)) - ampLp ((R t).inverse (f t))) =
    s⁻¹ • (ampLp (A (f (t+s))) - ampLp ((R t).inverse (f t)))
  rw [hChange, ← smul_add, sub_add_sub_cancel]


end QG.Scalar.Measurements.Stations
