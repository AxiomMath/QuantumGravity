import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourBound

/-! Laboratory derivatives of the leading colour and their transfer through a gate. -/

noncomputable section

open Set
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private marked_frame_derivative from QG.Scalar.Fields.Operators.MarkedWaitMovingFrame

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

/-- The phase-corrected laboratory path satisfies the pointwise generator
residual throughout the signed interval. -/
theorem BroadLeadingColour.path (h : BroadLeadingColour C w δ a j b l t F y g α V)
    (hy : BroadColourCentre C w δ a j b l t y g α) {θ : ℝ → ℝ}
    (hθ : BroadColourPhase c l t y g α θ) {G : Spectrum completedHilbert}
    {v : EnergyCore} (hv : ∃ k, finiteCount (base c) k v.1) {ε : ℝ}
    (hBound : ∀ s ∈ uIcc 0 t, ∀ u : EnergyCore, V s v.1 = u.1 →
      u.1 ∈ ((base c).F.number.power 4).domain →
      ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c (y s))) (Q : CoreEnd) (v' : completedHilbert.E),
        BroadQuadratic C w δ a j b hl hf (α s) (g s) Q →
        BroadColourDerivative F l Q u v' →
          let f := broadLabel c l y s
          BroadColourResidual c G l f (g s) (α s - (pairAmp f (g s)).im) u.1 v' ε) :
    let A : ℝ → Auto := fun s => pulseLabFrame (base c) completedSectors l (broadLabel c l y s)
    let X (s : ℝ) := cis (θ s) • A s (V s v.1)
    ∀ s ∈ uIcc 0 t, ∃ d a, HasDerivAt X d s ∧ Graph G.operator (X s) a ∧
      ‖d - (Complex.I*((-1/c.hbar : ℝ) : ℂ)) • a‖ ≤ ε := by
  intro A X s hs
  obtain ⟨hl, hf, Q, hQ, hStep⟩ := h.2 s hs
  obtain ⟨u, v', hu, hNumber, hDeriv, hv'⟩ := hStep v hv
  let f := broadLabel c l y
  let β := α s - (pairAmp (f s) (g s)).im
  have hResidual : BroadColourResidual c G l (f s) (g s) β (V s v.1) v' ε :=
    hu.symm ▸ hBound s hs u hu hNumber hl hf Q v' hQ hv'
  obtain ⟨B, z, q, a, hStone, hz, hq, ha, hErr⟩ := hResidual
  let drift := v' + Complex.I • (q + (pairAmp (f s) (g s)).im • V s v.1) +
    (Complex.I * (β : ℂ)) • V s v.1
  have hLab : HasDerivAt X (cis (θ s) • A s drift) s :=
    marked_frame_derivative (base c) completedSectors (completedSectors.scaling l) (hθ.2 s hs)
      (broad_displacement_derivative completedSectors c.quantum hy.label
        (hy.velocity s hs).1 (hy.velocity s hs).2 (hy.derivative s hs) (hy.weighted s hs)
        (hy.weightedDerivative s hs) hDeriv hz hStone hq)
  have hGraph : Graph G.operator (A s (V s v.1)) (A s a) := ha
  refine ⟨_, cis (θ s) • A s a, hLab,
    graphMem.mpr (G.operator.graph.smul_mem (cis (θ s)) (graphMem.mp hGraph)), ?_⟩
  let μ := Complex.I * ((-1/c.hbar : ℝ) : ℂ)
  change ‖cis (θ s) • A s drift - μ • (cis (θ s) • A s a)‖ ≤ ε
  rw [smul_comm μ (cis (θ s)), ← smul_sub, ← (A s).map_smul, ← map_sub, norm_smul,
    show ‖cis (θ s)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul, (A s).norm_map]
  exact hErr

/-- A phase of modulus one preserves the gate graph estimate and adds
the graph error multiplied by the absolute rate to the derivative residual. -/
theorem broad_gate_phase (A B : Spectrum completedHilbert) (G : Op completedHilbert)
    (hG : ‖G‖ ≤ 1) (κ : ℝ) {x d w : completedHilbert.E} {z : ℂ} (hz : ‖z‖ = 1)
    {M ε : ℝ}
    (h : ∀ y, Graph B.operator x y → ∃ a, Graph A.operator (G x) a ∧ ‖G y-a‖ ≤ M)
    (hw : Graph B.operator (z • x) w) (hd : ‖d-(Complex.I*(κ : ℂ)) • w‖ ≤ ε) :
    ∃ a, Graph A.operator (G (z • x)) a ∧
      ‖G d - (Complex.I * (κ : ℂ)) • a‖ ≤ ε + |κ| * M := by
  have hz₀ : z ≠ 0 := by
    intro hZero
    rw [hZero, norm_zero] at hz
    exact zero_ne_one hz
  have hx : Graph B.operator (z⁻¹ • (z • x)) (z⁻¹ • w) :=
    graphMem.mpr (B.operator.graph.smul_mem z⁻¹ (graphMem.mp hw))
  rw [inv_smul_smul₀ hz₀] at hx
  obtain ⟨a, ha, hM⟩ := h _ hx
  have hPhase : ‖G w - z • a‖ ≤ M := by
    nth_rw 1 [← smul_inv_smul₀ hz₀ w]
    rwa [map_smul, ← smul_sub, norm_smul, hz, one_mul]
  refine ⟨z • a, ?_, ?_⟩
  · rw [map_smul]
    exact graphMem.mpr (A.operator.graph.smul_mem z (graphMem.mp ha))
  · let μ := Complex.I * (κ : ℂ)
    have hSplit : G d - μ • (z • a) = G (d - μ • w) + μ • (G w - z • a) := by
      simp only [map_sub, map_smul, smul_sub]
      abel
    change ‖G d - μ • (z • a)‖ ≤ _
    rw [hSplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((G.le_of_opNorm_le hG _).trans_eq (one_mul _)).trans hd
    · rw [norm_smul, show ‖μ‖ = |κ| by
        rw [show μ = Complex.I * (κ : ℂ) from rfl, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_left hPhase (abs_nonneg _)

end QG.Scalar.Dynamics.Radiation
