import QG.Scalar.Dynamics.Radiation.SoftModes.BroadTangentCovariance
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentODE
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentControl
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadTangentBound

/-! A single symplectic endpoint for every inverse estimate along a signed segment. -/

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

private theorem broad_tangent_radial {R : ValidAmp → Amp} {K : ScreenOp}
    {P : ℝ} (hR : BroadTangentBound R P)
    (hK : ∀ x : ValidAmp, (K (amplitudePoint x.2)).1 = ampLp (R x))
    (u : amplitudeSpace) : |(⟪u,K u⟫_ℂ).re| ≤ P*‖u‖^2 := by
  obtain ⟨f,hf,rfl⟩ := point_repr u
  have he : K (amplitudePoint hf) = amplitudePoint (hR.valid ⟨f,hf⟩) :=
    Subtype.ext (hK ⟨f,hf⟩)
  have hn : ‖amplitudePoint hf‖ = normAmp f := ampLp_norm hf
  rw [he,amplitudePoint_inner,hn]
  exact hR.radial ⟨f,hf⟩

/-- The upper bound on the real radial form suffices here even for an
arbitrarily large imaginary multiplier at a fixed scale. -/
theorem broad_tangent_endpoint {A : ℝ → EndJ} {R : ℝ → ValidAmp → Amp}
    {V : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (hId : ∀ r v, V r r v = v)
    (hCompose : ∀ r s t v, V s t (V r s v) = V r t v)
    (hDer : ∀ r s, s ∈ uIcc 0 t → ∀ v : CoreJ, ∃ w : CoreJ,
      V r s v.1 = w.1 ∧ HasDerivAt (fun q => V r q v.1) ((Complex.I * (a : ℂ)) • (A s w).1) s)
    (hR : BroadDifferential (uIcc 0 t) R)
    (hA : ∀ s ∈ uIcc 0 t, BroadHessianAt c (R s) (A s)) :
    ∃ T : amplitudeSpace ≃L[ℝ] amplitudeSpace,
      (∀ u v, (⟪T u,T v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧
      (∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        T (amplitudePoint hf) = amplitudePoint hg →
        ∀ v, completedSectors.displacement g (V 0 t v) =
          V 0 t (completedSectors.displacement f v)) ∧
      ∀ P ≥ (0:ℝ), 4 * |t| * (|a| * P) ≤ 1 →
        (∀ s ∈ uIcc 0 t, BroadTangentBound (R s) P) →
        ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧
          ∀ x : ValidAmp, Amplitude (weightAmp (labelWeight 2) x.1) →
            ‖T.symm (amplitudePoint x.2) - amplitudePoint x.2‖ ≤
              4 * |t| * (|a| * P)*(normAmp x.1 + normAmp (weightAmp (labelWeight 2) x.1)) := by
  have hr := hR.smul (continuousOn_const : ContinuousOn (fun _ : ℝ => a) (uIcc 0 t))
  obtain ⟨K,M,hM,hBound,hCont,hEq,hSym⟩ := hr.screen isCompact_uIcc
  obtain ⟨T,hT⟩ := broad_tangent_ode K t hCont hM hBound
  refine ⟨T,broad_tangent_symplectic hT hSym,
    fun hf hg he => broad_tangent_covariance (c := c) (A := A) hId hCompose hDer
      hR hA hEq hT hf hg he,?_⟩
  intro P hP ht h
  have hP' := mul_nonneg (abs_nonneg a) hP
  have hR' (s : ℝ) (hs : s ∈ uIcc 0 t) := (h s hs).smul a
  obtain ⟨hInv,hImage⟩ := broad_tangent_control hT hP' ht
    (fun s hs => broad_tangent_radial (hR' s hs) (hEq s hs))
  refine ⟨hInv,?_⟩
  intro x hx
  rw [mul_assoc (4*|t|)]
  apply hImage _ _ (mul_nonneg hP' (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  intro s hs
  change ‖(K s (amplitudePoint x.2)).1‖ ≤ _
  rw [hEq s hs,ampLp_norm ((hR' s hs).valid x)]
  exact (hR' s hs).smooth x hx

end QG.Scalar.Dynamics.Radiation
