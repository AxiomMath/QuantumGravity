import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLeading
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLocalResidual

/-! Integrate the residual of the physical local group, retaining
the displacement at each endpoint and the common scalar phase. -/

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

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {I : Finset ℕ}
    {l t : ℝ} {G : QG.Scalar.Laboratory.NewtonLocalGroup c}
    {y : ℝ → Amp} {V : ℝ → Auto} {θ : ℝ → ℝ}

theorem MiddleLeading.bound (h : MiddleLeading C w I l t G y V θ)
    {v : CoreE} (hv : ∃ k, finiteCount (base c) k v.1) {ε : ℝ}
    (hBound : ∀ s ∈ uIcc 0 t, ∀ u : CoreE, V s v.1 = u.1 →
      MiddleResidual C w G I l (y s) u ε) :
    let A : ℝ → Auto := fun s => pulseLabFrame (base c) completedSectors l (broadLabel c l y s)
    let U : Auto := ((A 0).trans (G.flow ((-1/c.hbar)*t))).trans (A t).symm
    ‖U v.1 - broadPhased (V t) (θ t) v.1‖ ≤ |t| * ε := by
  intro A U
  obtain ⟨hl,hf,hc,hθ,hStart,step⟩ := h
  let α := fun s => ∑ i ∈ I, -(l^2 * (newtonCubicScalar C w i l (toAmp c (y s))/l^2) / c.hbar)
  let g := fun s => middleSpeed C w I hl (hf s)
  have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ∃ v', HasDerivAt (fun q => V q v.1) v' s ∧
        let f := broadLabel c l y s
        BroadColourResidual c G.generator l f (g s) (α s - (pairAmp f (g s)).im) (V s v.1) v' ε := by
    obtain ⟨B,Q,hB,hLine,hFlow⟩ := step s hs
    obtain ⟨u,v',hu,hNum,hd,hv'⟩ := hFlow v hv
    exact ⟨v',hd,hu.symm ▸ hBound s hs u hu hNum hl (hf s) B Q (α s) (g s) v' hB hLine hv'⟩
  choose! v' hd hp using hDer
  have hg (s : ℝ) (_ : s ∈ uIcc 0 t) :
      Amplitude (g s) ∧ Amplitude (weightAmp (labelWeight 1) (g s)) :=
    ⟨(middle_support C w I hl (hf s)).1,(middle_support C w I hl (hf s)).2.1 1⟩
  have hD := broad_moving_orbit (base c) completedSectors (completedSectors.scaling l)
    G.stone (-1/c.hbar) t (f := broadLabel c l y) (g := g) (v := fun q => V q v.1)
    (fun s => line_valid (hf s) l) hg hc.derivative hc.weighted hc.weightedDerivative hθ.2 hd hp
  have hOne : cis (θ 0) = 1 := by simp [cis,hθ.1]
  rw [hOne,one_smul,hStart] at hD
  change ‖cis (θ t) • A t (V t v.1) - G.flow ((-1/c.hbar)*t) (A 0 v.1)‖ ≤ _ at hD
  rw [norm_sub_rev, ← (A t).norm_map, map_sub]
  change ‖A t (cis (θ t) • V t v.1) -
    A t ((A t).symm (G.flow ((-1/c.hbar)*t) (A 0 v.1)))‖ ≤ _
  rwa [map_smul,LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Dynamics.Einstein
