import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourArc
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardPhase

/-! Duhamel comparison with both actual endpoints in laboratory
coordinates and the integrated phase in the moving frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Interval ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a l t : ℝ} {j : ℕ} {b : Bool} {F : QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy
local notation "CoreEnd" => Module.End ℂ EnergyCore
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {y g : ℝ → Amp} {α : ℝ → ℝ} {V : ℝ → Auto}


open Einstein (phasedCut)

/-- The integrated phase is a single isometry for all incident vectors. -/
def broadPhased (V : Auto) (θ : ℝ) : Auto :=
  phasedCut V (cis θ) (Complex.norm_exp_I_mul_ofReal θ)

theorem BroadLeadingColour.bound (h : BroadLeadingColour C w δ a j b l t F y g α V)
    (hy : BroadColourCentre C w δ a j b l t y g α) {θ : ℝ → ℝ}
    (hθ : BroadColourPhase c l t y g α θ) {G : Spectrum completedHilbert} {W : ℝ → Auto}
    (hG : Stone G W) {v : EnergyCore} (hv : ∃ k, finiteCount (base c) k v.1) {ε : ℝ}
    (hBound : ∀ s ∈ uIcc 0 t, ∀ u : EnergyCore, V s v.1 = u.1 →
      u.1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c (y s))) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic C w δ a j b hl hf (α s) (g s) Q →
        BroadColourDerivative F l Q u v' →
          let f := broadLabel c l y s
          BroadColourResidual c G l f (g s) (α s - (pairAmp f (g s)).im) u.1 v' ε) :
    let A : ℝ → Auto := fun s => pulseLabFrame (base c) completedSectors l (broadLabel c l y s)
    let U : Auto := ((A 0).trans (W ((-1/c.hbar)*t))).trans (A t).symm
    ‖U v.1 - broadPhased (V t) (θ t) v.1‖ ≤ |t| * ε := by
  intro A U
  have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
      ∃ v', HasDerivAt (fun q => V q v.1) v' s ∧
        let f := broadLabel c l y s
        BroadColourResidual c G l f (g s) (α s - (pairAmp f (g s)).im) (V s v.1) v' ε := by
    obtain ⟨hl,hf,Q,hQ,step⟩ := h.2 s hs
    obtain ⟨u,v',hu,hN,hd,hv'⟩ := step v hv
    exact ⟨v',hd,hu.symm ▸ hBound s hs u hu hN hl hf Q v' hQ hv'⟩
  choose! v' hd hp using hDer
  have hD := broad_moving_orbit (base c) completedSectors (completedSectors.scaling l)
    hG (-1/c.hbar) t (f := broadLabel c l y) (g := g) (v := fun q => V q v.1)
    hy.label hy.velocity hy.derivative hy.weighted hy.weightedDerivative hθ.2 hd hp
  have hStart : cis (θ 0) = 1 := by simp [cis,hθ.1]
  rw [hStart,one_smul,h.1] at hD
  change ‖cis (θ t) • A t (V t v.1) - W ((-1/c.hbar)*t) (A 0 v.1)‖ ≤ _ at hD
  rw [norm_sub_rev, ← (A t).norm_map, map_sub]
  change ‖A t (cis (θ t) • V t v.1) -
    A t ((A t).symm (W ((-1/c.hbar)*t) (A 0 v.1)))‖ ≤ _
  rwa [map_smul,LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Dynamics.Radiation
