import QG.Scalar.Fields.Newton.Cubic.NewtonCubicScale
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicJoint

/-! Translate the actual projected shell. The scalar and velocity come
from the same zero-spectator block. The quadratic has the local centre. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile profile_spec profile_edges)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (i : ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f)

/-- Laboratory input before displacement, on the free graph of the shell. -/
def newtonCubicScaled (c : Constants) {L : ℝ} (hL : 1 ≤ L) :
    movingEnergyCore (completedSectors.fock c.hbar).energy →ₗ[ℂ]
      (idealColourEnergyPower completedSectors c).domain :=
  LinearMap.codRestrict _ ((completedSectors.scaling L).toLinearMap.comp
    (movingEnergyCore (completedSectors.fock c.hbar).energy).subtype) (fun v => by
      obtain ⟨y,hy,_⟩ := sharpReturn_scaling_power c completedSectors (zero_lt_one.trans_le hL)
        (by norm_num : (0:ℝ) ≤ 253) (movingCorePower_graph (completedSectors.fock c.hbar).energy 253 v)
      exact hy.1)

/-- Real value at the moving centre before division by L². -/
def newtonCubicScalar (L : ℝ) (f : Amp) : ℝ :=
  let X := dilate L (L • f)
  (idealColourSymbol completedSectors (newtonCubicBlock C w i) X X).re

/-- The comoving label of the linear term, including the factor L. -/
def newtonCubicVelocity : Amp :=
  dilate L⁻¹ (idealColourVelocity completedSectors c (newtonCubicBlock C w i)
    (dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)))

/-- The laboratory quadratic from the portion of the centre meeting this shell. -/
def newtonCubicQuadratic :
    (idealColourEnergyPower completedSectors c).domain →ₗ[ℂ] completedHilbert.E :=
  let localX := idealColourLocalCenter_amplitude w i
    (dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L))
  idealColourQuadratic completedSectors c (newtonCubicShell C w i) localX.1 localX.2

/-- Removing the centre's annular cutoff gives exactly the same operator. -/
theorem newton_cubic_quadratic_eq
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f)))) :
    newtonCubicQuadratic C w i hL hf =
      idealColourQuadratic completedSectors c (newtonCubicShell C w i)
        (dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)) hW := by
  obtain ⟨_,_,bands⟩ := newton_cubic_bands C w
  obtain ⟨graph,_,symbol,_⟩ := bands i
  let hX := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
  let loc := idealColourLocalCenter_amplitude w i hX
  apply idealColourQuadratic_eq_of_symbol completedSectors c (newtonCubicShell C w i)
    loc.1 loc.2 graph symbol hX hW
  intro a ha z _
  exact (idealColourLocal_symbols C (ramp c) (profile c) (profile_edges c).1
    (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX ha (amplitude_valid c.quantum z)).2.2

theorem newton_cubic_quadratic_joint {t : ℝ}
    (v : (idealColourEnergyPower completedSectors c).domain)
    (hv : (completedSectors.jointEnergy (L*c.hbar) 1).P (Iic t) v = (v : completedHilbert.E)) :
    let Q := newtonCubicQuadratic C w i hL hf
    let r := idealColourCutRadius w i
    (completedSectors.jointEnergy (L*c.hbar) 1).P
      (Iic (t + L*(2*w.C₁/r + c.hbar*(6/r)) + 2)) (Q v) = Q v := by
  obtain ⟨V,hV,hT⟩ := newton_cubic_reference C w
  obtain ⟨_,_,bands⟩ := newton_cubic_bands C w
  obtain ⟨graph,_,symbol,_⟩ := bands i
  exact newton_cubic_reference_joint C (ramp c) (profile_spec c).1 (profile_edges c).1
    (profile_edges c).2 w completedSectors V hV (newtonCubicShell C w) hT i graph symbol
    (dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)) (zero_lt_one.trans_le hL) v hv

/-- Exact translated cubic in comoving coordinates, without the occupation factors. -/
theorem newton_cubic_translation (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f))
    (v : movingEnergyCore (completedSectors.fock c.hbar).energy)
    {G : Spectrum completedHilbert}
    (hG : Stone G (fun t => completedSectors.displacement (t • newtonCubicVelocity C w i hL hf)))
    {z : completedHilbert.E} (hz : Graph G.operator v.val z) :
    let S := completedSectors
    let D := S.scaling L
    let U := (S.displacement (L • f)).trans D
    let u := newtonCubicScaled c hL v
    let T := newtonCubicShell C w i
    let Q := newtonCubicQuadratic C w i hL hf
    ∃ h : U v.val ∈ (idealColourEnergyPower S c).domain,
      T ⟨U v.val,h⟩ = U (D.symm (T u) + newtonCubicScalar C w i L f • v.val +
        (D.symm (Q u) - c.hbar • z)) := by
  intro S D U u T Q
  obtain ⟨_,_,bands⟩ := newton_cubic_bands C w
  obtain ⟨graph,self,symbol,_⟩ := bands i
  obtain ⟨hX,hW,domain⟩ := newton_cubic_scale S c hL hf hfW
  let X := dilate L (L • f)
  let g := idealColourVelocity S c (newtonCubicBlock C w i) hX
  have hg : Amplitude g := idealColourVelocity_amplitude S c _ hX
  obtain ⟨F,hF⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  have hL₀ := zero_lt_one.trans_le hL
  have hScaled := newton_cubic_stone_scale S hL₀ hg hF hG hz
  have hU (y : completedHilbert.E) : U y = S.displacement X (D y) :=
    S.scaling_displacement hL₀ (line_valid hf L) y
  have hMem : U v.val ∈ (idealColourEnergyPower S c).domain := (domain v).2
  have hShift : S.displacement ((1:ℝ) • X) (u : completedHilbert.E) ∈
      (idealColourEnergyPower S c).domain := by
    rw [one_smul]
    exact hU v.val ▸ hMem
  obtain ⟨a,ha,hEq⟩ := idealColourQuadratic_cancel S c T hX hW graph symbol hg hF
    (idealColourSymbol_self_real S self X) (fun ha hb => idealColourVelocity_symbol S c self hX ha hb) u
  rw [graphUnique ha hScaled, idealColourConjugated_apply S c T hX hW 1 u hShift,
    ← newton_cubic_quadratic_eq C w i hL hf hW,
    show (-1/c.hbar : ℝ)⁻¹ = -c.hbar by rw [inv_div]; ring] at hEq
  have hInput : (⟨U v.val,hMem⟩ : (idealColourEnergyPower S c).domain) =
      ⟨S.displacement ((1:ℝ) • X) (u : completedHilbert.E),hShift⟩ :=
    Subtype.ext ((hU v.val).trans (congrArg (fun g => S.displacement g (u : completedHilbert.E))
      (one_smul ℝ X).symm))
  refine ⟨hMem,?_⟩
  rw [hInput, hU]
  apply (S.displacement ((1:ℝ) • X)).symm.injective
  rw [hEq, one_smul, LinearIsometryEquiv.symm_apply_apply, map_add, map_add, map_sub,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    map_real_smul D D.continuous, map_real_smul D D.continuous, neg_smul]
  change T u + newtonCubicScalar C w i L f • D v.val + -(c.hbar • D z) + Q u = _
  abel

end QG.Scalar.Fields
