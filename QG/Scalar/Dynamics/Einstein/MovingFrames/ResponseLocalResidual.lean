import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLocalResidual
import QG.Scalar.Dynamics.Einstein.Response.ResponseCurve
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseExtreme
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseLabClip
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSquareTail

/-! `sp:II:dy:local`. The low tail, the laboratory clip and the square tail all allow any
inverse power on the full incident range R ≤ L^(2/3). -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

variable {s : ResponseScale} {y : ℕ → Amp}

/-- The physical profile error on a column in a moving laboratory frame. -/
theorem response_remainder (P : BroadPureExtension cube Z.window) (hδ : 0 < δ) (ha : 0 < a)
    {v : ℕ → completedHilbert.E} (hy : BroadLabels c s.L y)
    (h : ScaleColumn (base c).F.energy s 1 v) {A : ℝ} (hA : 0 ≤ A)
    (hSmall : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ A * openingRadius W 1 (s.L n))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ b,
      let u := pulseLabFrame (base c) completedSectors (s.L n) (s.L n • toAmp c (y n)) (v n)
      ∃ z, Tendsto (fun k => broadRemainder Y P 0 0 b false k u) atTop (𝓝 z) ∧
        ‖z‖ ≤ s.L n^(-p) := by
  obtain ⟨_,_,hMoment⟩ := h.lab_moment completedSectors rfl hy.centre 103
  filter_upwards [hMoment,
    s.large.eventually (middle_remainder_of_cuts Y P hδ ha (2*c.hbar*(A^2+1)) p),
    h.lab_clip completedSectors rfl hy.centre 102 (show 0 < p+1 by positivity),
    response_square_tail W hA hy h hSmall (show 0 < p+205 by positivity)]
    with n hPower cut clip sqTail
  have hCut := cut zero_le_one hPower.choose_spec.1
  simp only [mul_one] at hCut
  exact hCut clip sqTail

theorem response_opening_small (W : Windows) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => openingRadius W 1 (L n)) atTop (𝓝 0) := by
  simpa only [openingRadius,one_div,responseRoot,Function.comp_def] using
    tendsto_inv_atTop_zero.comp (response_root_large W hL)

include Y in
/-- The same retained shells work for every incident scale and requested accuracy. -/
theorem response_local_residual (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    (hδ : 0 < δ) (ha : 0 < a) {v : ℕ → CoreE} {x : ℕ → Amp}
    (hx : MiddleInput (fun n => openingRadius W 1 (s.L n)) x)
    (h : ScaleColumn (base c).F.energy s 1 (fun n => (v n).1))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ (z : Bool) (I : Finset ℕ),
      MiddleKeepTo Z.window.d z (s.L n^(W.stage (s.L n))) I →
      MiddleResidual cube Z.window (F z) I (s.L n) (toEnergy c (x n)) (v n)
        (|(-1/c.hbar:ℝ)| * (3 * s.L n^(-p))) := by
  have hSmallRadius := response_opening_small W s.large
  obtain ⟨hy,hw,A,hA,hSmall⟩ := hx.labels (c := c) s.large hSmallRadius
  have hGen := middle_generator_of_bounds Y hF (v := v)
    (ρ := fun n => s.L n^(W.stage (s.L n))) (ε := fun n => s.L n^(-p))
    s.large hy hA hSmall (response_extreme cube Z.window W (v := v) hy hw h hp)
    (fun P _ hq _ hD hd => response_remainder Y P hδ ha hq h hD hd hp)
  exact hGen.mono fun _ hn _ _ hI => hn.residual hI

end QG.Scalar.Dynamics.Einstein
