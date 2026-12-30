import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadGatePath
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLeadingPath

/-! Transfer the leading laboratory comparison to a second Stone flow
with a bounded gate on the same phase-corrected path. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a₀ l t : ℝ} {j : ℕ} {b : Bool} {F : QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy
local notation "CoreEnd" => Module.End ℂ EnergyCore
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {y g : ℝ → Amp} {α : ℝ → ℝ} {V : ℝ → Auto}

/-- The same leading path compares the original and gated Stone flows
at their exact laboratory input and their common signed time. -/
theorem BroadLeadingColour.gated (h : BroadLeadingColour C w δ a₀ j b l t F y g α V)
    (hy : BroadColourCentre C w δ a₀ j b l t y g α) {θ : ℝ → ℝ}
    (hθ : BroadColourPhase c l t y g α θ) {G : Spectrum completedHilbert} {W : ℝ → Auto}
    (hG : Stone G W) {v : EnergyCore} (hv : ∃ k, finiteCount (base c) k v.1) {ε : ℝ}
    (hBound : ∀ s ∈ uIcc 0 t, ∀ u : EnergyCore, V s v.1 = u.1 →
      u.1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c (y s))) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic C w δ a₀ j b hl hf (α s) (g s) Q →
        BroadColourDerivative F l Q u v' →
          let f := broadLabel c l y s
          BroadColourResidual c G l f (g s) (α s - (pairAmp f (g s)).im) u.1 v' ε)
    (A : Spectrum completedHilbert) {U : ℝ → Auto} (hU : Stone A U)
    (P : Op completedHilbert) (hP : ‖P‖ ≤ 1) {a M : ℝ}
    (hGate : ∀ s ∈ uIcc 0 t,
      let x : completedHilbert.E := pulseLabFrame (base c) completedSectors l (broadLabel c l y s) (V s v.1)
      ‖P x-x‖ ≤ a ∧ ∀ w, Graph G.operator x w →
        ∃ z, Graph A.operator (P x) z ∧ ‖P w-z‖ ≤ M) :
    let J : Auto := pulseLabFrame (base c) completedSectors l (broadLabel c l y 0)
    let τ := (-1/c.hbar)*t
    ‖U τ (J v.1) - W τ (J v.1)‖ ≤ 2*a + |t| *(ε+|(-1/c.hbar : ℝ)| *M) + |t| *ε := by
  intro J τ
  let κ := -1/c.hbar
  let frame (s : ℝ) : Auto := pulseLabFrame (base c) completedSectors l (broadLabel c l y s)
  let X (s : ℝ) := cis (θ s) • frame s (V s v.1)
  have hStart : X 0 = J v.1 := by
    have hPhase : cis (θ 0) = 1 := by simp [cis, hθ.1]
    simpa only [X, hPhase, one_smul, h.1] using (show frame 0 v.1 = J v.1 from rfl)
  have hPhaseNorm (s : ℝ) : ‖cis (θ s)‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hNear (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖P (X s)-X s‖ ≤ a := by
    dsimp only [X]
    rw [map_smul, ← smul_sub, norm_smul, hPhaseNorm, one_mul]
    exact (hGate s hs).1
  have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) : ∃ d z, HasDerivAt X d s ∧
      Graph A.operator (P (X s)) z ∧ ‖P d-(Complex.I * (κ : ℂ)) • z‖ ≤ ε+|κ| *M := by
    obtain ⟨d, w₁, hd, hw, hErr⟩ := h.path hy hθ hv hBound s hs
    obtain ⟨z, hz, hDefect⟩ :=
      broad_gate_phase A G P hP κ (hPhaseNorm s) (hGate s hs).2 hw hErr
    exact ⟨d, z, hd, hz, hDefect⟩
  have hNew := broad_gate_path hU P κ t X hDer
    (hNear 0 left_mem_uIcc) (hNear t right_mem_uIcc)
  rw [hStart] at hNew
  have hOld := h.bound hy hθ hG hv hBound
  change ‖(frame t).symm (W τ (J v.1))-cis (θ t) • V t v.1‖ ≤ |t| *ε at hOld
  have hOldLab : ‖W τ (J v.1)-X t‖ ≤ |t| *ε := by
    rw [← (frame t).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply,
      (frame t).map_smul] at hOld
    exact hOld
  calc
    _ ≤ ‖U τ (J v.1)-X t‖+‖X t-W τ (J v.1)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])

end QG.Scalar.Dynamics.Radiation
