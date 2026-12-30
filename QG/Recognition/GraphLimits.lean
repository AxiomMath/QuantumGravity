import QG.Recognition.Resolvent
import QG.Recognition.Weak

/-! Identify the limiting maximal graphs without an a priori common core.
Both input and output converge in norm. The reverse construction lifts by
the adjoint isometries, so even an into-identification suffices. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {ι : Type} {l : Filter ι} {H : Hilbert} {K : ι → Hilbert}

def GraphRecovery (l : Filter ι) (J : ∀ i, Iso (K i) H)
    (T : ∀ i, PartialOp (K i)) (v w : H.E) : Prop :=
  ∃ x y : ∀ i, (K i).E, (∀ i, Graph (T i) (x i) (y i)) ∧
    Tendsto (fun i => J i (x i)) l (𝓝 v) ∧ Tendsto (fun i => J i (y i)) l (𝓝 w)

variable {J : ∀ i, Iso (K i) H} {B : ∀ i, Spectrum (K i)} {L : Spectrum H}
    {f : ℝ → ℝ}

theorem graphLimitIff (hf : Continuous f)
    (hr : ∀ z, Tendsto (fun i => includeOp (J i) 1 z) l (𝓝 z))
    (hc : ∀ z, Tendsto (fun i => includeOp (J i) ((B i).bounded (inverseShift f)) z)
      l (𝓝 (L.bounded (inverseShift f) z))) [l.NeBot] (v w : H.E) :
    Graph (L.mult (fun e => (f e : ℂ))) v w ↔
      GraphRecovery l J (fun i => (B i).mult (fun e => (f e : ℂ))) v w := by
  rw [graphResolvent L hf]
  constructor
  · intro he
    let z := w - Complex.I • v
    let a := fun i => (J i).toContinuousLinearMap.adjoint z
    let x := fun i => (B i).bounded (inverseShift f) (a i)
    have hx : Tendsto (fun i => J i (x i)) l (𝓝 v) := he ▸ hc z
    refine ⟨x, fun i => a i + Complex.I • x i, fun i => inverseGraph _ hf _, hx, ?_⟩
    have ha : Tendsto (fun i => J i (a i)) l (𝓝 z) := hr z
    simpa only [z, map_add, map_smul, sub_add_cancel] using ha.add (hx.const_smul Complex.I)
  rintro ⟨x, y, hg, hx, hy⟩
  have hb (i) : ‖includeOp (J i) ((B i).bounded (inverseShift f))‖ ≤ 1 :=
    (includeBound _ _).trans (boundedNorm _ (inverseBB hf) zero_le_one (inverseBound f))
  have hl := movingInput hb hc (hy.sub (hx.const_smul Complex.I))
  exact tendsto_nhds_unique (hl.congr fun i => by
    rw [← map_smul, ← map_sub, includeApply, (graphResolvent (B i) hf _ _).mp (hg i)]) hx

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar} {U : Identifications A C}

theorem energyGraphLimits (hp : Products A C U) (hf : Continuous f) (v w : C.H.E) :
    Graph (C.D.energy.mult (fun e => (f e : ℂ))) v w ↔
      GraphRecovery A.grid.tail U (fun i => (A.osc i).dyn.energy.mult (fun e => (f e : ℂ))) v w :=
  graphLimitIff hf (includedWord hp [])
    (includedWord hp [.energy _ (inverseContinuous hf) (inverseBB hf)]) v w

theorem fieldGraphLimits (hp : Products A C U) (z : Label) (hf : Continuous f) (v w : C.H.E) :
    Graph ((C.D.field z).mult (fun e => (f e : ℂ))) v w ↔
      GraphRecovery A.grid.tail U (fun i => ((A.osc i).dyn.field z).mult (fun e => (f e : ℂ))) v w :=
  graphLimitIff hf (includedWord hp [])
    (includedWord hp [.field z _ (inverseContinuous hf) (inverseBB hf)]) v w

end QG.Recognition
