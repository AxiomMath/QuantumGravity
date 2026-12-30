import QG.Scalar.Fields.Newton.Readings.HighFlightLift
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentCovariance

/-! The exact Weyl action of the tangent endpoint in the interaction frame. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private broad_label_ae from QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentCovariance
open private response_weight_flight from QG.Scalar.Dynamics.Einstein.Response.ResponseCurveFree

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

local notation "CoreJ[" c "]" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
local notation "ScreenOp" => amplitudeSpace →L[ℝ] amplitudeSpace

/-- Lifting the tangent through the free clock transports the Weyl operators.
Undoing the endpoint flight implements the original conjugated tangent. -/
theorem high_flight_covariance {c : Constants} {t : ℝ} {p rate : ℝ → ℝ}
    {A : ℝ → Module.End ℂ CoreJ[c]} {R : ℝ → ValidAmp → Amp}
    {K : ℝ → ScreenOp} {V : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    {T : amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (hp0 : p 0 = 0) (hp : ∀ s ∈ uIcc 0 t, HasDerivAt p (rate s) s)
    (hId : ∀ r v, V r r v = v)
    (hCompose : ∀ r s t v, V s t (V r s v) = V r t v)
    (hDer : ∀ r s, s ∈ uIcc 0 t → ∀ v : CoreJ[c], ∃ w : CoreJ[c],
      V r s v.1 = w.1 ∧ HasDerivAt (fun q => V r q v.1)
        ((Complex.I * ((-1/c.hbar : ℝ) : ℂ)) • (A s w).1) s)
    (hR : BroadDifferential (uIcc 0 t) R)
    (hA : ∀ s ∈ uIcc 0 t,
      BroadHessianAt c (fun x => rate s • (Complex.I • weightAmp (fun k => c.hbar * ‖k‖) x.val) +
        R s x) (A s))
    (hK : ∀ s ∈ uIcc 0 t, ∀ x : ValidAmp,
      (K s (amplitudePoint x.2)).1 = ampLp ((-1/c.hbar : ℝ) • highFlightDirection (p s) (R s) x))
    (hT : ∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v t = T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : T (amplitudePoint hf) = amplitudePoint hg) (v : completedHilbert.E) :
    let U := (V 0 t).trans (translations (base c).F.charge c.hbar (-(p t), 0)).symm
    completedSectors.displacement g (U v) = U (completedSectors.displacement f v) := by
  let a := (-1/c.hbar : ℝ)
  let F : Unitary completedHilbert completedHilbert :=
    translations (base c).F.charge c.hbar (-(p t), 0)
  refine broad_tangent_density completedSectors T ((V 0 t).trans F.symm) ?_ hf hg he v
  intro x y hx hy hxW hxy u
  obtain ⟨b, hb0, hbt, hbd⟩ := hT (amplitudePoint hx)
  have hpCont : ContinuousOn p (uIcc 0 t) :=
    fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have hDiff := (high_flight_differential hR hpCont).smul
    (continuousOn_const : ContinuousOn (fun _ : ℝ => a) (uIcc 0 t))
  obtain ⟨z, hz, hzW, hdz⟩ := hDiff.tangentPath hK hx hxW hb0 hbd
  let q (s : ℝ) := freeFlight (p s) (z s)
  have hq (s : ℝ) : Amplitude (q s) := freeFlight_valid (p s) (hz s)
  have hqW (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (q s)) := by
    dsimp only [q]
    rw [response_weight_flight]
    exact freeFlight_valid (p s) (hzW s m)
  have hVel (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ d : Amp, BroadHessian c (q s) d (A s) ∧
      HasDerivAt (fun b => ampLp (q b)) (ampLp (a • d)) s ∧
      HasDerivAt (fun b => ampLp (weightAmp (labelWeight 1) (q b)))
        (ampLp (weightAmp (labelWeight 1) (a • d))) s := by
    have hValid (w : ValidAmp) : Amplitude (R s w) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (R s w)) := by
      have hc := hR.curve (fun _ => w) continuousOn_const
      exact ⟨hc.valid s hs, hc.weighted s hs⟩
    obtain ⟨_, hd, hdW⟩ := hdz s hs
    obtain ⟨h₁, h₂⟩ := high_flight_lift c (hp s hs) hz hzW hValid hd hdW
    exact ⟨_, hA s hs ⟨q s, hq s⟩ (hqW s), h₁, h₂⟩
  have hCov := broad_hessian_covariance (c := c) (A := A) hId hCompose hDer hq hqW hVel u
  have hStart : ampLp (q 0) = ampLp x := by
    simp only [q, hp0, freeFlight_zero]
    exact (hdz 0 left_mem_uIcc).1.trans (congrArg Subtype.val hb0)
  have hEnd : ampLp (z t) = ampLp y :=
    (hdz t right_mem_uIcc).1.trans (congrArg Subtype.val (hbt.trans hxy))
  have hWeyl (w : completedHilbert.E) :
      F (completedSectors.displacement (z t) w) = completedSectors.displacement (q t) (F w) := by
    change translations (completedSectors.fock c.hbar).charge c.hbar (-(p t), 0)
        (completedSectors.displacement (z t) w) = completedSectors.displacement (q t)
        (translations (completedSectors.fock c.hbar).charge c.hbar (-(p t), 0) w)
    rw [translations_time, translations_time]
    exact completedSectors.free_displacement c.quantum (p t) (hz t) w
  apply F.injective
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [← completedSectors.displacement_congr (hz t) hy (broad_label_ae (hz t) hy hEnd),
    hWeyl, LinearIsometryEquiv.apply_symm_apply, hCov,
    completedSectors.displacement_congr (hq 0) hx (broad_label_ae (hq 0) hx hStart)]

end QG.Scalar.Fields
