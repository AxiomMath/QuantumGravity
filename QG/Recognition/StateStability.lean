import QG.Recognition.StateInclusion

/-! The lower bound uses only product convergence and arbitrary included
states. Recovery is stable under a strongly convergent isometric change. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar} {J : Identifications A C}
    {R : Type} {ρ : ∀ i, Density (Idle (A.H i) R)} {σ : Density (Idle C.H R)}

theorem includedCostLimit (hp : Products A C J) (h : IncludedLimit A C J ρ σ)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => ((ρ i).read (amplify R ((A.osc i).dyn.energy.bounded (cost b)))).re)
      A.grid.tail (𝓝 (σ.read (amplify R (C.D.energy.bounded (cost b)))).re) := by
  obtain ⟨τ, hi, ht⟩ := h
  let T := fun i => includeOp (J i) ((A.osc i).dyn.energy.bounded (cost b))
  have hu (i) : ‖T i‖ ≤ b :=
    (includeBound _ _).trans (boundedNorm _ (costBB hb.le) hb.le (costBound hb.le))
  have hl (v : C.H.E) : Tendsto (fun i => T i v) A.grid.tail (𝓝 (C.D.energy.bounded (cost b) v)) :=
    includedWord hp [.energy _ (costCont b) (costBB hb.le)] v
  have hh := varyingReadLimit ht hb (fun i => (amplifyBound R (T i)).trans (hu i))
    (amplifyLimits hu hl)
  apply (Complex.continuous_re.tendsto _).comp
  exact hh.congr fun i => includedReading (hi i) _

theorem lowerInto (hp : Products A C J) (h : IncludedLimit A C J ρ σ) :
    jointMean σ C.D.energy ≤ liminf (fun i => jointMean (ρ i) (A.osc i).dyn.energy) A.grid.tail := by
  rw [meanRead]
  refine iSup_le fun b => ?_
  rw [← (ENNReal.tendsto_ofReal (includedCostLimit hp h b.property)).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
  rw [meanRead]
  exact le_iSup (fun d : {r : ℝ // 0 < r} =>
    ENNReal.ofReal ((ρ i).read (amplify R ((A.osc i).dyn.energy.bounded (cost d.val)))).re) b

def postIso (V : A.grid.Index → Iso C.H C.H) (J : Identifications A C) :
    Identifications A C := fun i => (V i).comp (J i)

theorem stableStates {V : A.grid.Index → Iso C.H C.H}
    (hv : ∀ x, Tendsto (fun i => V i x) A.grid.tail (𝓝 x))
    (hp : Products A C (postIso V J)) (he : EnergyComparison A C J) :
    EnergyComparison A C (postIso V J) := by
  intro R hr σ
  refine ⟨fun _ => lowerInto hp, ?_⟩
  intro hm
  obtain ⟨ρ, ⟨τ, hi, ht⟩, hl⟩ := (he R σ).2 hm
  exact ⟨ρ, ⟨fun i => includeDensity (V i) (τ i), fun i =>
    includedTwice (hi i) (includeBlocks (V i) _), pushedLimit hv ht⟩, hl⟩

end QG.Recognition
