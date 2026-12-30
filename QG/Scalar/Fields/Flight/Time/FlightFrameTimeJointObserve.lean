import QG.Scalar.Fields.Flight.Time.FlightFrameTimeObserve

/-! Paired scalar observations use a common rate and independent spectra. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

def FlightFrameTimeSpectrum {c : Constants} (B : StationaryEnergy c) (i : Slot)
    (q v : ℝ → Amp) (T C : ℝ) (d : ℝ → Space3 → ℂ) : Prop :=
  ∀ t ∈ Icc 0 T, Measurable (d t) ∧
    (∀ a, derivWeight a (d t) =ᵐ[volume]
      ⇑(flightFrameTimeGradient B i (q t) a (coordinates 2 (v t)))) ∧
    Integrable (fun k => (1+‖k‖)^11 * ‖d t k‖) ∧
    (∫ k, (1+‖k‖)^11 * ‖d t k‖) ≤ C

theorem flight_frame_time_joint_observe (B : StationaryEnergy c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) (j : ℕ)
    {T : ℝ} (hT : 0 < T) :
    ∃ p : ℕ, ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
    let data := fun v : ℝ → Amp =>
      ContinuousOn (coordinates 2 ∘ v) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, AmpCore c (v t) ∧ xNorm 17 (v t) ≤ X ∧
        normAmp (weightedAmp (toAmp c (v t)) (fun k => (bracket k)⁻¹ ^ (j+1))) ≤ Y
    ∀ {q : ℝ → E} {v w : ℝ → Amp}, MapsTo q (Icc 0 T) K → ContinuousOn q (Icc 0 T) →
    data v → data w →
    ∃ d e : ℝ → Space3 → ℂ, FlightFrameTimeSpectrum B i (y ∘ q) v T (C*X) d ∧
      FlightFrameTimeSpectrum B i (y ∘ q) w T (C*X) e ∧
      ∀ (a : Option Axis) (z : ℝ → Space3), ContinuousOn z (Icc 0 T) →
      let f := fun u : ℝ → Amp => fun t =>
        (flightFrameTimeAxis a (flightFrameTimeValue B i (y (q t)) (u t)) (z t) : ℂ)
      let P := fun t ξ => flightFrameTimeObserve a (z t) (d t) ξ +
        Complex.I * flightFrameTimeObserve a (z t) (e t) ξ
      ContinuousOn (fun t => f v t + Complex.I * f w t) (Icc 0 T) ∧
      (∀ ξ, ContinuousOn (fun t => P t ξ) (Icc 0 T)) ∧
      ∀ (g : ℝ → ℂ), ContinuousOn g (Icc 0 T) →
      ∀ {A : ℝ}, 0 ≤ A → (∀ t ∈ Icc 0 T, ‖g t‖ ≤ A) →
      let J := fun ξ => ∫ t in (0:ℝ)..T, g t * P t ξ
      Integrable J ∧
        ((∫ t in (0:ℝ)..T, g t * (f v t + Complex.I * f w t)) =
          ((radialAngularFactor / flightFrameTimeVolume : ℝ) : ℂ) * ∫ ξ, J ξ) ∧
        (∀ ξ, ‖J ξ‖ ≤ D * A * X / (1+‖ξ‖)^4) ∧
        (∀ ξ, ‖J ξ‖ ≤ D * A * Y * (1+‖ξ‖)^p) := by
  obtain ⟨p, C, hC, D, hD, observe⟩ := flight_frame_time_observe B hI hK hKI hy hc i j hT
  refine ⟨p, C, hC, 2 * D, by positivity, ?_⟩
  intro X Y hX hY data q v w hq hq' hv hw
  obtain ⟨d, hd, observeV⟩ := observe hX hY hq hq' hv.1 hv.2
  obtain ⟨e, he, observeW⟩ := observe hX hY hq hq' hw.1 hw.2
  refine ⟨d, e, hd, he, ?_⟩
  intro a z hz f P
  have hGraph : ContinuousOn (fun t => flightFrameTimeGraph B i (y (q t))) (Icc 0 T) := by
    have h := (flight_frame_time_graph B hy hc i).continuousOn.comp
      (hq'.prodMk (continuousOn_const (c := (0:Space3))))
      (fun t ht => ⟨hKI (hq ht), mem_univ _⟩)
    have hZero (u : Amp) : DS.translate 0 u = u := by
      funext k
      simp [DS.translate, cis]
    simpa only [Function.comp_def, neg_zero, hZero] using h
  have hf (u : ℝ → Amp) (hu : ContinuousOn (coordinates 2 ∘ u) (Icc 0 T)) :
      ContinuousOn (f u) (Icc 0 T) := by
    have hLift := hGraph.clm_apply hu
    cases a with
    | none =>
      exact Complex.continuous_ofReal.comp_continuousOn
        (((scalarDerivativeBCF [] (by simp)).continuous.comp_continuousOn hLift).eval hz)
    | some b =>
      dsimp only [f, flightFrameTimeAxis, flightFrameTimeValue]
      simp only [scalarDerivativeBCF_partialD]
      exact Complex.continuous_ofReal.comp_continuousOn
        (((scalarDerivativeBCF [b] (by simp)).continuous.comp_continuousOn hLift).eval hz)
  obtain ⟨hPd, integrateD⟩ := observeV a z hz
  obtain ⟨hPe, integrateE⟩ := observeW a z hz
  refine ⟨(hf v hv.1).add (continuousOn_const.mul (hf w hw.1)),
    fun ξ => (hPd ξ).add (continuousOn_const.mul (hPe ξ)), ?_⟩
  intro g hg A hA hga J
  let Jd (ξ : Space3) := ∫ t in (0:ℝ)..T, g t * flightFrameTimeObserve a (z t) (d t) ξ
  let Je (ξ : Space3) := ∫ t in (0:ℝ)..T, g t * flightFrameTimeObserve a (z t) (e t) ξ
  obtain ⟨hJd, eqD, tailD, smallD⟩ := integrateD g hg hA hga
  obtain ⟨hJe, eqE, tailE, smallE⟩ := integrateE g hg hA hga
  change Integrable Jd at hJd
  change Integrable Je at hJe
  have combine {u v : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 T))
      (hv : ContinuousOn v (Icc 0 T)) :
      (∫ t in (0:ℝ)..T, g t * (u t + Complex.I * v t)) =
        (∫ t in (0:ℝ)..T, g t * u t) + Complex.I * (∫ t in (0:ℝ)..T, g t * v t) := by
    have hDist (t : ℝ) : g t * (u t + Complex.I * v t) =
        g t * u t + Complex.I * (g t * v t) := by ring
    have hLeft : IntervalIntegrable (fun t => g t * u t) volume 0 T :=
      (hg.mul hu).intervalIntegrable_of_Icc hT.le
    have hRight : IntervalIntegrable (fun t => g t * v t) volume 0 T :=
      (hg.mul hv).intervalIntegrable_of_Icc hT.le
    simp only [hDist]
    rw [intervalIntegral.integral_add hLeft (hRight.const_mul Complex.I),
      intervalIntegral.integral_const_mul]
  have hSplit : J = fun ξ => Jd ξ + Complex.I * Je ξ :=
    funext fun ξ => combine (hPd ξ) (hPe ξ)
  have hNorm (ξ : Space3) : ‖J ξ‖ ≤ ‖Jd ξ‖ + ‖Je ξ‖ := by
    rw [hSplit]
    simpa only [norm_mul, Complex.norm_I, one_mul] using norm_add_le (Jd ξ) (Complex.I * Je ξ)
  refine ⟨hSplit ▸ hJd.add (hJe.const_mul Complex.I), ?_, ?_, ?_⟩
  · change (∫ t in (0:ℝ)..T, g t * f v t) =
      ((radialAngularFactor / flightFrameTimeVolume : ℝ) : ℂ) * ∫ ξ, Jd ξ at eqD
    change (∫ t in (0:ℝ)..T, g t * f w t) =
      ((radialAngularFactor / flightFrameTimeVolume : ℝ) : ℂ) * ∫ ξ, Je ξ at eqE
    rw [combine (hf v hv.1) (hf w hw.1), eqD, eqE, hSplit,
      integral_add hJd (hJe.const_mul Complex.I), integral_const_mul]
    ring
  · intro ξ
    refine (hNorm ξ).trans ((add_le_add (tailD ξ) (tailE ξ)).trans_eq ?_)
    ring
  · intro ξ
    refine (hNorm ξ).trans ((add_le_add (smallD ξ) (smallE ξ)).trans_eq ?_)
    ring

end QG.Scalar.Fields
