import QG.Scalar.Dynamics.Einstein.MarkedWords.CutEndpoint
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcVariation

/-! The signed physical rotation admits a cut expansion between its
two laboratory frames. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore Jc)

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {δ a t : ℝ} {j : ℕ → ℕ} {b : Bool} {L : ℕ → ℝ}
    {y g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ} {V : ℕ → ℝ → ℝ → Auto}
    {G : ℕ → Spectrum completedHilbert} {W : ℕ → ℝ → Auto}

/-- The variation supplies the forward expansion of the signed arc.
Restoring the scalar phase gives the expansion of its displaced automorphism. -/
theorem cut_arc {A : ℕ → ℝ → EndJ} (hL : Tendsto L atTop atTop)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n))
    (hA : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, BroadQuadraticLift C w δ a (j n) b (L n)
      (y n s) (g n s) (α n s) (A n s))
    (hV : BroadJointFlow Jc L t (-1/c.hbar) A V) (hW : ∀ n, Stone (G n) (W n))
    (hD : ∀ q : ℕ → ℝ, (∀ n, q n ∈ uIcc 0 t) →
      BroadJointDefect C w δ a j b L (fun n => y n (q n)) G)
    {R : ℕ → Tangent} (hImpl : ∀ᶠ n in atTop, ImplementsCut completedSectors (V n 0 t) (R n)) :
    ∃ R' : ℕ → Tangent, R' =ᶠ[atTop] R ∧ CutExpansion completedSectors c.hbar L
      (fun n => ((pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) 0)).trans
        (W n ((-1/c.hbar)*t))).trans
          (pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) t)).symm) R' := by
  have hPhaseExists (n : ℕ) : ∃ θ : ℝ → ℝ, θ 0 = 0 ∧
      (BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n) →
        BroadColourPhase c (L n) t (y n) (g n) (α n) θ) := by
    by_cases h : BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n)
    · obtain ⟨θ, hθ⟩ := h.phase
      exact ⟨θ, hθ.1, fun _ => hθ⟩
    · exact ⟨fun _ => 0, rfl, fun hn => (h hn).elim⟩
  choose θ hZero hθ using hPhaseExists
  have hPhase := hc.mono hθ
  have hArc := broad_arc_variation hL hc hPhase hA hV hW hD
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hExp := hArc.expansion hJ hL (r := fun _ => 0) (s := fun _ => t)
    (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc)
  obtain ⟨R', hR, hCut⟩ := cut_endpoint (x := base c) hV hImpl hExp
  refine ⟨R', hR, hCut.phase (ω := fun n => cis (θ n t))
    (fun n => Complex.norm_exp_I_mul_ofReal _) ?_⟩
  intro n v
  exact (broad_arc_exit (c := c) (y := y n) (l := L n) (t := t) (hZero n) (W n) v).symm

end QG.Scalar.Dynamics.Einstein
