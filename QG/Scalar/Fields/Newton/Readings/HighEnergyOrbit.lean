import QG.Scalar.Fields.Newton.Readings.HighEnergyLift
import QG.Scalar.Fields.Newton.Readings.HighEnergyRotate
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentCovariance

/-! The smooth energy orbit of an interaction-frame tangent through an arbitrary anchor. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private broad_label_ae from QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Lift the ordinary interaction-frame tangent through the chosen energy
representative and recover the physical equation after applying the free clock. -/
theorem high_energy_orbit (c : Constants) {t r : ℝ} (hr : r ∈ uIcc 0 t)
    {p rate : ℝ → ℝ} {R : ℝ → ValidAmp → Amp} {K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace}
    {S : ℝ → Amp → Amp} (hp : ∀ s ∈ uIcc 0 t, HasDerivAt p (rate s) s)
    (hR : BroadDifferential (uIcc 0 t) R)
    (hK : ∀ s ∈ uIcc 0 t, ∀ x : ValidAmp, (K s (amplitudePoint x.2)).1 =
      ampLp ((-1 / c.hbar : ℝ) • highFlightDirection (p s) (R s) x))
    (hS : ∀ s ∈ uIcc 0 t, ∀ x, SmoothEnergy x → SmoothEnergy (S s x))
    (hEq : ∀ s ∈ uIcc 0 t, ∀ x, ∀ hx : AmpCore c x, QG.Scalar.Laboratory.newtonSignedLabel c (S s x) =ᵐ[volume]
      rate s • QG.Scalar.Laboratory.newtonSignedLabel c x + R s ⟨toAmp c x, hx.2⟩)
    {v : ℝ → amplitudeSpace} (hd : ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
    {y : Amp} (hy : AmpCore c y) (hi : v r = amplitudePoint hy.2) :
    ∃ z : ℝ → Amp, ∃ hz : ∀ s, AmpCore c (z s),
      z r = y ∧ ∀ s ∈ uIcc 0 t, v s = amplitudePoint (hz s).2 ∧
        HasDerivAt (fun q => ampLp (freeFlight (p q) (z q)))
          (ampLp (vectorField (S s (freeFlight (p s) (z s))))) s := by
  let a : ℝ := -1 / c.hbar
  have hpCont : ContinuousOn p (uIcc 0 t) :=
    fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have hDiff := (high_flight_differential hR hpCont).smul
    (continuousOn_const : ContinuousOn (fun _ : ℝ => a) (uIcc 0 t))
  choose x hx hRep using fun s => point_repr (v s)
  let d (s : ℝ) : ValidAmp := ⟨x s, hx s⟩
  let g (s : ℝ) := a • highFlightDirection (p s) (R s) (d s)
  let U := amplitudeSpace.subtypeL.restrictScalars ℝ
  have hX (s : ℝ) : ampLp (d s).1 = (v s).1 := congrArg Subtype.val (hRep s)
  have hCont : ContinuousOn (fun s => ampLp (d s).1) (uIcc 0 t) :=
    (show ContinuousOn (fun s => (v s).1) (uIcc 0 t) from fun s hs =>
      (U.continuous.continuousAt.comp (hd s hs).continuousAt).continuousWithinAt).congr
        (fun s _ => hX s)
  have hg : BroadSmoothCurve (uIcc 0 t) g := hDiff.curve d hCont
  have hVel (s : ℝ) (hs : s ∈ uIcc 0 t) : (K s (v s)).1 = ampLp (g s) := by
    rw [← hRep s]
    exact hK s hs (d s)
  have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => (v q).1) (ampLp (g s)) s := by
    rw [← hVel s hs]
    exact U.hasFDerivAt.comp_hasDerivAt s (hd s hs)
  obtain ⟨z, hz, hAnchor, hOrbit⟩ := high_energy_lift c hr hg hDer hy hi
  refine ⟨z, hz, hAnchor, fun s hs => ⟨(hOrbit s hs).1, ?_⟩⟩
  let b : ValidAmp := ⟨toAmp c (z s), (hz s).2⟩
  have hb := hDiff.curve (fun _ => b) continuousOn_const
  have hG : g s =ᵐ[volume] a • highFlightDirection (p s) (R s) b := by
    apply broad_label_ae (hg.valid s hs) (hb.valid s hs)
    rw [← hVel s hs, (hOrbit s hs).1]
    exact hK s hs b
  let q := freeFlight (p s) (z s)
  have hq := high_flight_core c (p s) (hz s)
  have hRow := hEq s hs q hq.1
  have hInput : (⟨toAmp c q, hq.1.2⟩ : ValidAmp) =
      ⟨freeFlight (p s) (toAmp c (z s)), freeFlight_valid _ (hz s).2⟩ :=
    Subtype.ext hq.2.1
  rw [hInput] at hRow
  have hEnergy : Amplitude (toEnergy c (g s)) :=
    (amplitude_norm_of_order (QG.Scalar.Laboratory.newton_energy_label c 0 (hg.valid s hs) (hg.weighted s hs 1)).1).1
  exact high_energy_rotate c (hp s hs) hz hEnergy (hS s hs q hq.1.1)
    (hOrbit s hs).2 hG hRow

end QG.Scalar.Fields
