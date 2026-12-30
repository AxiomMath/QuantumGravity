import QG.Scalar.Fields.Newton.Readings.HighArcGraph
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow

/-! Differentiation at a signed date with the actual radial generator and
the two fixed coefficients of the fitted Hamiltonian. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open Scattering.RadialRegistration (base before)
open private broad_arc_cancel from QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The phase-corrected comparison has precisely the scaled displaced
remainder and the error of replacing the temporal maximum. -/
theorem high_arc_derivative {σ : Comparison completedHilbert} (F : Factors (before c σ))
    {l t q : ℝ} (hl : 0 < l) (hq : q ∈ uIcc 0 t) {y D : ℝ → Amp}
    {θ : ℝ → ℝ} {a : Amp → ℝ} {B Q : EndJ} {K : ℝ}
    (hy : SmoothEnergy (y q)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hD : NewtonJetLine completedSectors (toAmp c (y q)) a (D q) B K)
    (hd : HasDerivAt (fun u => ampLp (broadLabel c l y u)) (ampLp (highVelocity c l (y q) (D q))) q)
    (hwgt : ∀ s, Amplitude (weightAmp (labelWeight 1) (broadLabel c l y s - broadLabel c l y q)))
    (hdw : HasDerivAt (fun u => ampLp (weightAmp (labelWeight 1)
      (broadLabel c l y u - broadLabel c l y q)))
      (ampLp (weightAmp (labelWeight 1) (highVelocity c l (y q) (D q)))) q)
    (hθ : BroadColourPhase c l t y (fun u => highVelocity c l (y u) (D u))
      (fun u => highAction c l (y u) (a (toAmp c (y u)))) θ)
    {v : ℝ → completedHilbert.E} {p : CoreJ} (he : v q = p.val)
    (hv : HasDerivAt v ((Complex.I * ((-1/c.hbar:ℝ):ℂ)) • ((highFreeEnergy c + Q) p).val) q)
    (T : Op completedHilbert) {w : completedHilbert.E} {z : (before c σ).H.E}
    (hw : let V := pulseLabFrame (base c) completedSectors l (broadLabel c l y q)
          Graph (base c).F.energy.operator (V p.val) w)
    (hz : let V := pulseLabFrame (base c) completedSectors l (broadLabel c l y q)
          Graph (before c σ).F.energy.operator (F.radial (V p.val)) z) (s : ℝ) :
    let V := pulseLabFrame (base c) completedSectors l (broadLabel c l y q)
    let W (u : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(l*u)*c.hbar)
    let U := broadArcFlow c l y θ W
    let δ := highJetError c l (y q) T (a (toAmp c (y q))) B Q p
    ∃ r : completedHilbert.E, ‖r‖ ≤ l * ‖z - F.radial (w + l • T (V p.val))‖ ∧
      HasDerivAt (fun u => U u s (v u)) (U q s ((-(Complex.I * ((-1/c.hbar:ℝ):ℂ))) • (δ + r))) q := by
  intro V W U δ
  obtain ⟨hg,hg',G,A,x,u,r,hG,hA,hx,hu,hCancel,hr⟩ :=
    high_arc_graph F hl hy (hf q) hD T Q p hw hz
  refine ⟨r,hr,?_⟩
  have hE := movingCorePower_graph (completedSectors.fock c.hbar).energy 1
    (newtonJointToFree completedSectors c p)
  rw [Nat.cast_one] at hE
  have hFree : Graph ((completedSectors.fock c.hbar).energy.power 1) p.val _ := hE
  have h := broad_moving_differential (base c) completedSectors (completedSectors.scaling l)
    hG (-1/c.hbar) s q (fun b => line_valid (hf b) l) hg hg' hd hwgt hdw
    (hθ.2 q hq) hv (a := x) hA (he.symm ▸ hFree) (he.symm ▸ hu) (he.symm ▸ hx)
  dsimp only at h
  rw [he] at h
  erw [broad_arc_cancel (x := x)
    (d := (pairAmp (broadLabel c l y q) (highVelocity c l (y q) (D q))).im) hCancel,
    sub_sub_cancel] at h
  let A' := broadPhased (pulseLabFrame (base c) completedSectors l (broadLabel c l y s)) (θ s)
  exact (A'.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    q h

end QG.Scalar.Fields
