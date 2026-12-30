import QG.Scalar.Fields.Flight.Optics.FlightWavePolar
import QG.Scalar.Fields.Flight.Screen.FlightFrameFactor

/-! Approximate the two normalized probe inputs by physical labels. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Fields QG.Scalar.Geometry Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

/-- Undo the ordered frame corrections before the leading exponential. -/
def stationWaveUndo (A : FrameOp) (q : List (Factor)) (v : amplitudeSpace) : amplitudeSpace :=
  NormedSpace.exp (-A) (q.foldl (fun u d => NormedSpace.exp (-flightFramePart d) u) v)

/-- Two physical labels approximate the preimages of a probe and its imaginary multiple. -/
def StationWaveApprox (c : Constants) (A : FrameOp) (q : List (Factor)) (r : Label → ℂ)
    {z : Amp} (hz : Amplitude z) (M : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ w u : Label,
    ‖ampLp (amplitude c.hbar w) - (stationWaveUndo A q (amplitudePoint hz)).val‖ ≤ ε ∧
    ‖ampLp (amplitude c.hbar u) - (stationWaveUndo A q (Complex.I • amplitudePoint hz)).val‖ ≤ ε ∧
    |(r w).re - (r u).im| ≤ 2 * (M * normAmp z) + ε

private def stationWaveForward (A : FrameOp) (q : List Factor) (v : amplitudeSpace) :
    amplitudeSpace :=
  q.foldr (fun d u => NormedSpace.exp (flightFramePart d) u) (NormedSpace.exp A v)

private theorem stationWave_exp_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) :
    NormedSpace.exp A (NormedSpace.exp (-A) v) = v := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  exact congrArg (fun B : E →L[ℝ] E => B v) h

private theorem stationWave_forward_undo (A : FrameOp) (q : List Factor) (v : amplitudeSpace) :
    stationWaveForward A q (stationWaveUndo A q v) = v := by
  have hFold (l : List Factor) (x : amplitudeSpace) :
      l.foldr (fun d u => NormedSpace.exp (flightFramePart d) u)
        (l.foldl (fun u d => NormedSpace.exp (-flightFramePart d) u) x) = x := by
    induction l generalizing x with
    | nil => rfl
    | cons d l ih =>
      rw [List.foldl_cons, List.foldr_cons, ih, stationWave_exp_cancel]
  rw [stationWaveForward, stationWaveUndo, stationWave_exp_cancel, hFold]

private theorem stationWave_forward_continuous (A : FrameOp) (q : List Factor) :
    Continuous (stationWaveForward A q) := by
  have hFold (l : List Factor) :
      Continuous (fun v : amplitudeSpace => l.foldr (fun d u => NormedSpace.exp (flightFramePart d) u) v) := by
    induction l with
    | nil => exact continuous_id
    | cons d l ih =>
      exact (NormedSpace.exp (flightFramePart d)).continuous.comp ih
  exact (hFold q).comp (NormedSpace.exp A).continuous

private theorem stationWave_label_dense (c : Constants) :
    DenseRange (fun w : Label => amplitudePoint (amplitude_valid c.quantum w)) := by
  apply Metric.denseRange_iff.mpr
  intro v ε hε
  obtain ⟨f, hf, rfl⟩ := point_repr v
  obtain ⟨w, hw⟩ := label_dense c.quantum hf hε
  refine ⟨w, ?_⟩
  rw [dist_comm, dist_eq_norm]
  change ‖ampLp (amplitude c.hbar w) - ampLp f‖ < ε
  rwa [← ampLp_sub (amplitude_valid c.quantum w) hf,
    ampLp_norm (amplitude_sub (amplitude_valid c.quantum w) hf)]

/-- The approximate two-label bound is equivalent to the exact transported probe bound. -/
theorem stationWaveApprox_iff {c : Constants} {T : Tangent} {A : FrameOp} {q : List (Factor)}
    (hT : ∀ w : Label, (stationWaveTest c T w).val =
      (q.foldr (fun d u => NormedSpace.exp (flightFramePart d) u)
        (NormedSpace.exp A (amplitudePoint (amplitude_valid c.quantum w)))).val)
    {r : Label → ℂ} {U V : QG.Scalar.Laboratory.FaceOneBody} (h : FlightWavePair c T r U V)
    {z : Amp} (hz : Amplitude z) (M : ℝ) :
    StationWaveApprox c A q r hz M ↔
    |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz)| ≤ 2 * (M * normAmp z) := by
  let G (w : Label) := amplitudePoint (amplitude_valid c.quantum w)
  let F (y : amplitudeSpace) := (stationWaveForward A q y).val
  let v := QG.Scalar.Laboratory.faceOneBodyOfAmp z hz
  let p₀ := (stationWaveUndo A q (amplitudePoint hz),
    stationWaveUndo A q (Complex.I • amplitudePoint hz))
  let read (p : amplitudeSpace × amplitudeSpace) : ℝ :=
    2 * (⟪F p.1,U.val⟫_ℂ).im - 2 * (⟪F p.2,V.val⟫_ℂ).im
  have hF : Continuous F := continuous_subtype_val.comp (stationWave_forward_continuous A q)
  have hRead : Continuous read :=
    ((Complex.continuous_im.comp ((hF.comp continuous_fst).inner
      (𝕜 := ℂ) continuous_const)).const_mul 2).sub
    ((Complex.continuous_im.comp ((hF.comp continuous_snd).inner
      (𝕜 := ℂ) continuous_const)).const_mul 2)
  have hLabel (w u : Label) : read (G w, G u) = (r w).re - (r u).im := by
    change 2 * (⟪(stationWaveForward A q (G w)).val,U.val⟫_ℂ).im -
      2 * (⟪(stationWaveForward A q (G u)).val,V.val⟫_ℂ).im = _
    rw [stationWaveForward, stationWaveForward, ← hT w, ← hT u]
    exact congrArg₂ (· - ·) (h w).1 (h u).2
  have hValue : read p₀ = flightWaveProbe c T r v := by
    have hDense (x : QG.Scalar.Laboratory.FaceOneBody) : (comap (stationWaveTest c T) (𝓝 x)).NeBot :=
      comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp (flight_probe_dense c T x))
    let _ := hDense v
    let _ := hDense (Complex.I • v)
    rw [flightWaveProbe, (h.limit v).1.limUnder_eq, (h.limit (Complex.I • v)).2.limUnder_eq]
    simp only [read, F, p₀, stationWave_forward_undo]
    rfl
  have hNearby (η : ℝ) (hη : 0 < η) :
      ∃ δ > 0, ∀ w u : Label, dist (G w) p₀.1 < δ → dist (G u) p₀.2 < δ →
        abs (|(r w).re - (r u).im| - |flightWaveProbe c T r v|) < η := by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp
      (hRead.abs.continuousAt (x := p₀)) η hη
    refine ⟨δ, hδ, fun w u hw hu => ?_⟩
    have hp : dist (G w, G u) p₀ < δ := by
      rw [Prod.dist_eq]
      exact max_lt hw hu
    simpa only [Real.dist_eq, hLabel, hValue] using hδ' hp
  have hDist (w : Label) (y : amplitudeSpace) :
      dist (G w) y = ‖ampLp (amplitude c.hbar w) - y.val‖ := by
    rw [dist_eq_norm]
    rfl
  constructor
  · intro hApprox
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨δ, hδ, hδ'⟩ := hNearby (η / 2) (half_pos hη)
    let ε := min (δ / 2) (η / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (half_pos hη)
    obtain ⟨w, u, hw, hu, hBound⟩ := hApprox ε hε
    have hSmall : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hDistW : dist (G w) p₀.1 ≤ ε := by simpa only [hDist, p₀] using hw
    have hDistU : dist (G u) p₀.2 ≤ ε := by simpa only [hDist, p₀] using hu
    have hNear := (abs_lt.mp (hδ' w u (hDistW.trans_lt hSmall) (hDistU.trans_lt hSmall))).1
    have hεη : ε ≤ η / 2 := min_le_right _ _
    change |flightWaveProbe c T r v| ≤ 2 * (M * normAmp z) + η
    linarith only [hBound, hNear, hεη]
  · intro hBound ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hNearby ε hε
    have hDense : DenseRange G := stationWave_label_dense c
    have hMin : 0 < min δ ε := lt_min hδ hε
    obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp hDense p₀.1 _ hMin
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hDense p₀.2 _ hMin
    rw [dist_comm] at hw hu
    refine ⟨w, u, ?_, ?_, ?_⟩
    · simpa only [hDist, p₀] using hw.le.trans (min_le_right δ ε)
    · simpa only [hDist, p₀] using hu.le.trans (min_le_right δ ε)
    · have hNear := (abs_lt.mp (hδ' w u (hw.trans_le (min_le_left δ ε))
        (hu.trans_le (min_le_left δ ε)))).2
      change |flightWaveProbe c T r v| ≤ 2 * (M * normAmp z) at hBound
      linarith only [hBound, hNear]

end QG.Scalar.Measurements.Stations
