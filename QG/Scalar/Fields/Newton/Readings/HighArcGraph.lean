import QG.Scalar.Fields.Newton.Readings.HighArcTerms
import QG.Scalar.Fields.Newton.Readings.HighDirection
import QG.Scalar.Fields.Newton.Readings.HighFreeJoint
import QG.Scalar.Fields.Newton.Readings.HighWaitStone
import Mathlib.Tactic.Module

/-! Cancellation of both first-order Stone actions on the physical energy graph.
The error of the temporal exclusion is measured before the time rescaling. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering
open Scattering.RadialRegistration (base before)
open private ordinaryStone_exists weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "CoreJ" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert

private theorem high_arc_scalar {H : Hilbert} {l : ℝ} (hl : 0 < l)
    (κ d a : ℝ) (u w q b e z x : H.E) :
    let r := x - l • ((l*d) • u + (l⁻¹ • e + q) + l • w)
    let err := (l:ℂ)^2 • (w - ((a:ℂ) • u + ((l⁻¹:ℝ):ℂ) • b + ((l⁻¹:ℝ):ℂ)^2 • z))
    κ • ((x - (err + r)) - (e + z)) =
      (κ*l) • (q+b) + (κ * (l^2 * (d+a))) • u := by
  intro r err
  dsimp only [err, r]
  simp only [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_inv]
  have h : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  match_scalars <;> field_simp [h] <;> ring

variable {l : ℝ} {y D : Amp} {a : Amp → ℝ} {B : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))} {K : ℝ}

/-- The graph of the physical generator after multiplying the signed
duration by the incident scale. The first variation includes the
Stone generator of the free rotation. -/
theorem high_arc_graph {σ : Comparison completedHilbert} (F : Factors (before c σ))
    (hl : 0 < l) (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y))
    (hD : NewtonJetLine completedSectors (toAmp c y) a D B K)
    (T : Op completedHilbert) (Q : EndJ) (v : CoreJ)
    {w : completedHilbert.E} {z : (before c σ).H.E}
    (hw : let V : Auto := pulseLabFrame (base c) completedSectors l (l • toAmp c y)
          Graph (base c).F.energy.operator (V v.val) w)
    (hz : let V : Auto := pulseLabFrame (base c) completedSectors l (l • toAmp c y)
          Graph (before c σ).F.energy.operator (F.radial (V v.val)) z) :
    let V : Auto := pulseLabFrame (base c) completedSectors l (l • toAmp c y)
    let g := highVelocity c l y D
    let W (s : ℝ) : Auto := pulseRadialWait (x := before c σ) F (-(l*s)*c.hbar)
    let δ := highJetError c l y T (a (toAmp c y)) B Q v
    Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
      ∃ (G A : Spectrum completedHilbert) (x u r : completedHilbert.E),
        Stone G W ∧ Stone A (fun s => completedSectors.displacement (s • g)) ∧
        Graph G.operator (V v.val) (V x) ∧ Graph A.operator v.val u ∧
        (-1/c.hbar) • ((x - (δ + r)) - ((highFreeEnergy c + Q) v).val) =
          u + highAction c l y (a (toAmp c y)) • v.val ∧
        ‖r‖ ≤ l * ‖z - F.radial (w + l • T (V v.val))‖ := by
  intro V g W δ
  let g₀ := Complex.I • weightAmp (fun k => c.hbar*‖k‖) (toAmp c y)
  let κ := -1/c.hbar
  obtain ⟨hg₀,hgW⟩ := high_free_line c hy hf
  have hg₁ : Amplitude (g₀ + D) := amplitude_add hg₀ hD.valid
  have hg : Amplitude g := line_valid hg₁ (κ*l)
  refine ⟨hg,?_,?_⟩
  · dsimp only [g,highVelocity]
    rw [weightAmp_real_smul, weighted_amp_add]
    exact line_valid (amplitude_add (hgW 1) (hD.weighted 1)) _
  obtain ⟨G,hG,hLift⟩ := high_wait_stone (x := before c σ) F l
  obtain ⟨A,hA⟩ := ordinaryStone_exists completedSectors hg
  obtain ⟨X,hX⟩ := ordinaryStone_exists completedSectors hg₀
  obtain ⟨Y,hY⟩ := ordinaryStone_exists completedSectors hD.valid
  obtain ⟨Z,hZ⟩ := ordinaryStone_exists completedSectors hg₁
  obtain ⟨q,hq,hFree⟩ := high_free_joint c hl hy hf v
  have hAdd : Graph Z.operator v.val (q + (B v).val) :=
    ordinary_graph_add completedSectors hg₀ hD.valid hX hY hZ (hq X hX) (hD.stone Y hY v)
  have hStone := ordinary_graph_real_smul completedSectors (κ*l) hZ hA hAdd
  let R : Auto := F.radial
  let x : completedHilbert.E := l • V.symm (R.symm z)
  let u := (κ*l) • (q + (B v).val)
  let w' : completedHilbert.E := w + l • T (V v.val)
  let r : completedHilbert.E := x - l • V.symm w'
  refine ⟨G,A,x,u,r,hG,hA,?_,hStone,?_,?_⟩
  · have hZ' : Graph (before c σ).F.energy.operator (F.radial (V v.val))
        (F.radial (F.radial.symm z)) := by rw [F.radial.apply_symm_apply]; exact hz
    dsimp only [x]
    rw [← Complex.coe_smul, map_smul, V.apply_symm_apply, Complex.coe_smul]
    exact hLift hZ'
  · have hRef : V.symm w' = (l*xNorm 0 y^2) • v.val + (l⁻¹ • (highFreeEnergy c v).val + q) +
        l • V.symm (T (V v.val)) := by
      have he : w = (l*xNorm 0 y^2) • V v.val + V (l⁻¹ • (highFreeEnergy c v).val + q) :=
        graphUnique hw hFree
      dsimp only [w']
      rw [he]
      simp only [← Complex.coe_smul, map_add, map_smul, V.symm_apply_apply]
    dsimp only [r,δ,highJetError]
    rw [hRef]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
      Submodule.coe_add,Submodule.coe_smul]
    exact high_arc_scalar (H := completedHilbert) hl κ (xNorm 0 y^2) (a (toAmp c y))
      v.val (V.symm (T (V v.val))) q (B v).val (highFreeEnergy c v).val (Q v).val x
  · let z₁ : completedHilbert.E := z
    change ‖l • V.symm (R.symm z₁) - l • V.symm w'‖ ≤ l * ‖z₁ - R w'‖
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hl.le, V.symm.norm_map]
    have he : ‖R.symm z₁ - w'‖ = ‖z₁ - R w'‖ := by
      rw [← R.norm_map (_ - _), map_sub, R.apply_symm_apply]
    exact le_of_eq (congrArg (l * ·) he)

end QG.Scalar.Fields
