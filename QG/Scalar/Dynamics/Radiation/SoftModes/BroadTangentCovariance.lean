import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadDifferentialScreen
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadTangentLift
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadHessianDrift
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDifferentialAlgebra
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTangentDensity

/-! Transport on the full Weyl representation by the real tangent equation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

local notation "ScreenOp" => amplitudeSpace →L[ℝ] amplitudeSpace

variable {t : ℝ}

private theorem broad_label_ae {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (h : ampLp f = ampLp g) : f =ᵐ[volume] g := by
  apply (frameRep_ampLp hf).symm.trans
  rw [h]
  exact frameRep_ampLp hg

/-- Recover smooth representatives of the tangent path, preserving the
ordinary derivative and the order-one weighted derivative at both ends. -/
theorem BroadDifferential.tangentPath {R : ℝ → ValidAmp → Amp}
    (hR : BroadDifferential (uIcc 0 t) R) {K : ℝ → ScreenOp}
    (hK : ∀ s ∈ uIcc 0 t, ∀ x : ValidAmp, (K s (amplitudePoint x.2)).1 = ampLp (R s x))
    {v : ℝ → amplitudeSpace} {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (hi : v 0 = amplitudePoint hf)
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s) :
    ∃ (p : ℝ → Amp) (hp : ∀ s, Amplitude (p s)),
      (∀ s m, Amplitude (weightAmp (labelWeight m) (p s))) ∧
      ∀ s ∈ uIcc 0 t, ampLp (p s) = (v s).1 ∧
        HasDerivAt (fun q => ampLp (p q)) (ampLp (R s ⟨p s,hp s⟩)) s ∧
        HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1) (p q)))
          (ampLp (weightAmp (labelWeight 1) (R s ⟨p s,hp s⟩))) s := by
  choose z hz he using fun s => point_repr (v s)
  let x (s : ℝ) : ValidAmp := ⟨z s,hz s⟩
  let U := amplitudeSpace.subtypeL.restrictScalars ℝ
  have hX (s : ℝ) : ampLp (x s).1 = (v s).1 := congrArg Subtype.val (he s)
  have hCont : ContinuousOn (fun s => ampLp (x s).1) (uIcc 0 t) :=
    (show ContinuousOn (fun s => (v s).1) (uIcc 0 t) from
      fun s hs => (U.continuous.continuousAt.comp (hd s hs).continuousAt).continuousWithinAt).congr
        (fun s _ => hX s)
  have hr := hR.curve x hCont
  have hEq (s : ℝ) (hs : s ∈ uIcc 0 t) : (K s (v s)).1 = ampLp (R s (x s)) := by
    rw [← he s]
    exact hK s hs (x s)
  have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => (v q).1) (ampLp (R s (x s))) s := by
    rw [← hEq s hs]
    exact U.hasFDerivAt.comp_hasDerivAt s (hd s hs)
  obtain ⟨p,hp,hw',h⟩ := broad_tangent_lift hf hw hi hr.valid hDer hr.weighted hr.continuousWeighted
  refine ⟨p,hp,hw',?_⟩
  intro s hs
  obtain ⟨he',h₁,h₂⟩ := h s hs
  let u : ValidAmp := ⟨p s,hp s⟩
  have he'' : amplitudePoint u.2 = v s := Subtype.ext he'
  have e : ampLp (R s (x s)) = ampLp (R s u) := by
    rw [← hEq s hs, ← hK s hs u, he'']
  have hu := hR.curve (fun _ => u) continuousOn_const
  have e' : ampLp (weightAmp (labelWeight 1) (R s (x s))) =
      ampLp (weightAmp (labelWeight 1) (R s u)) := by
    apply ampLp_congr (hr.weighted s hs 1) (hu.weighted s hs 1)
    filter_upwards [broad_label_ae (hr.valid s hs) (hu.valid s hs) e] with k hk
    change (labelWeight 1 k : ℂ) • R s (x s) k = (labelWeight 1 k : ℂ) • R s u k
    rw [hk]
  rw [e] at h₁
  rw [e'] at h₂
  exact ⟨he',h₁,h₂⟩

/-- The sign of the joint generator is also the sign in the real
tangent equation. Transport first on smooth labels, then by density. -/
theorem broad_tangent_covariance {A : ℝ → EndJ} {R : ℝ → ValidAmp → Amp}
    {K : ℝ → ScreenOp} {V : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    {T : amplitudeSpace ≃L[ℝ] amplitudeSpace}
    (hId : ∀ r v, V r r v = v)
    (hCompose : ∀ r s t v, V s t (V r s v) = V r t v)
    (hDer : ∀ r s, s ∈ uIcc 0 t → ∀ v : CoreJ, ∃ w : CoreJ,
      V r s v.1 = w.1 ∧ HasDerivAt (fun q => V r q v.1) ((Complex.I * (a : ℂ)) • (A s w).1) s)
    (hR : BroadDifferential (uIcc 0 t) R)
    (hA : ∀ s ∈ uIcc 0 t, BroadHessianAt c (R s) (A s))
    (hK : ∀ s ∈ uIcc 0 t, ∀ x : ValidAmp, (K s (amplitudePoint x.2)).1 = ampLp (a • R s x))
    (hT : ∀ u, ∃ v : ℝ → amplitudeSpace, v 0 = u ∧ v t = T u ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (he : T (amplitudePoint hf) = amplitudePoint hg) (v : completedHilbert.E) :
    completedSectors.displacement g (V 0 t v) =
      V 0 t (completedSectors.displacement f v) := by
  refine broad_tangent_density completedSectors T (V 0 t) ?_ hf hg he v
  intro x y hx hy hw hxy u
  obtain ⟨p,hp,hp',hd⟩ := hT (amplitudePoint hx)
  have hR' := hR.smul (continuousOn_const : ContinuousOn (fun _ : ℝ => a) (uIcc 0 t))
  obtain ⟨z,hz,hw',hdz⟩ := hR'.tangentPath hK hx hw hp hd
  have hs : ampLp (z 0) = ampLp x := (hdz 0 left_mem_uIcc).1.trans (congrArg Subtype.val hp)
  have ht : ampLp (z t) = ampLp y :=
    (hdz t right_mem_uIcc).1.trans (congrArg Subtype.val (hp'.trans hxy))
  rw [← completedSectors.displacement_congr (hz t) hy (broad_label_ae (hz t) hy ht),
    ← completedSectors.displacement_congr (hz 0) hx (broad_label_ae (hz 0) hx hs)]
  exact broad_hessian_covariance (c := c) (A := A) hId hCompose hDer hz hw'
    (fun s hs => ⟨_,hA s hs ⟨z s,hz s⟩ (hw' s),(hdz s hs).2⟩) u

end QG.Scalar.Dynamics.Radiation
