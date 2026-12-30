import QG.Recognition.Blocks

/-! Lower semicontinuity for arbitrary included states, allowing infinite mean. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H} {R : Type}
    {σ : Density (Idle C.H R)} {τ : A.grid.Index → Density (Idle C.H R)}

theorem jointLimits (hc : ColumnLimits A.net C.D.S J)
    {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f) (v : Idle C.H R) :
    Tendsto (fun i => jointCarry R (J i) (A.osc i).dyn.energy f v)
      A.grid.tail (𝓝 (amplify R (C.D.energy.bounded f) v)) := by
  obtain ⟨M, hm, h⟩ := bbBound hb
  exact amplifyLimits (M := M) (fun i => (carryBound _ _).trans (boundedNorm _ hb hm h))
    (energyLimits hc hf hb) v

theorem costLimits (hc : ColumnLimits A.net C.D.S J)
    (hp : Tendsto (fun i => predual (τ i) σ) A.grid.tail (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => ((τ i).read (jointCarry R (J i) (A.osc i).dyn.energy (cost b))).re)
      A.grid.tail (𝓝 (σ.read (amplify R (C.D.energy.bounded (cost b)))).re) :=
  (Complex.continuous_re.tendsto _).comp
    (varyingReadLimit hp hb (fun i => jointBound R (J i) _ (costBB hb.le) hb.le (costBound hb.le))
      (jointLimits hc (costCont b) (costBB hb.le)))

theorem lowerState (hc : ColumnLimits A.net C.D.S J)
    {ρ : ∀ i, Density (Idle (A.H i) R)} (h : IncludedLimit A C (asIso J) ρ σ) :
    jointMean σ C.D.energy ≤ liminf (fun i => jointMean (ρ i) (A.osc i).dyn.energy) A.grid.tail := by
  obtain ⟨τ, hi, hp⟩ := h
  rw [meanRead]
  refine iSup_le fun b => ?_
  rw [← (ENNReal.tendsto_ofReal (costLimits hc hp b.property)).liminf_eq]
  refine liminf_le_liminf ?_
  refine Eventually.of_forall fun i => ?_
  rw [meanIncluded (J := J i) (hi i)]
  exact le_iSup (fun d : {r : ℝ // 0 < r} =>
    ENNReal.ofReal ((τ i).read (jointCarry R (J i) (A.osc i).dyn.energy (cost d.val))).re) b

end QG.Recognition
