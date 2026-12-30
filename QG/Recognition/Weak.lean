import QG.Recognition.Products
import QG.Recognition.WordLaws

/-! Weak convergence on all finite combinations, including zero limiting
mass, and the diagonal coherent cases. Isometries into the limit suffice. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {ι : Type}

def WeakReadings (l : Filter ι) (μ : ι → Measure ℝ) (ν : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → IsBoundedBorel f →
    Tendsto (fun i => ∫ e, f e ∂μ i) l (𝓝 (∫ e, f e ∂ν))

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar} {J : Identifications A C}

theorem includedWord (hp : Products A C J) (w : List (BoundedLetter 0)) (v : C.H.E) :
    Tendsto (fun i => includeOp (J i) (boundedWord (A.osc i).dyn w 0) v)
      A.grid.tail (𝓝 (boundedWord C.D w 0 v)) := by
  have h := (hp 0 w {0} isCompact_singleton).1 v |>.tendsto_at (Set.mem_singleton _)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [wordError, sub_apply, dist_eq_norm, sub_zero] using
    tendsto_iff_dist_tendsto_zero.mp h

theorem includedMoving (hp : Products A C J) (w : List (BoundedLetter 0))
    {v : ∀ i, (A.H i).E} {u : C.H.E}
    (hv : Tendsto (fun i => J i (v i)) A.grid.tail (𝓝 u)) :
    Tendsto (fun i => J i (boundedWord (A.osc i).dyn w 0 (v i)))
      A.grid.tail (𝓝 (boundedWord C.D w 0 u)) := by
  obtain ⟨M, _, hm⟩ := wordBound hbar w
  have hb (i : A.grid.Index) : ‖includeOp (J i) (boundedWord (A.osc i).dyn w 0)‖ ≤ M :=
    (includeBound _ _).trans (hm _ _ _)
  exact (movingInput hb (includedWord hp w) hv).congr fun i => includeApply _ _ _

def GroundLimits (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C) : Prop :=
  Tendsto (fun i => J i (A.osc i).dyn.S.vacuum) A.grid.tail (𝓝 C.D.S.vacuum)

theorem physicalGround {U : ∀ i, Unitary (A.H i) C.H} (hc : ColumnLimits A.net C.D.S U) :
    GroundLimits A C (asIso U) := columnAt hc []

theorem includedColumn (hp : Products A C J) (hg : GroundLimits A C J) (w : Words) :
    Tendsto (fun i => J i ((A.osc i).dyn.S.column w)) A.grid.tail (𝓝 (C.D.S.column w)) := by
  induction w with
  | nil => exact hg
  | cons a w ih => exact includedMoving hp [.fixed a] (v := fun i => (A.osc i).dyn.S.column w) ih

theorem includedCombo (hp : Products A C J) (hg : GroundLimits A C J) (c : Coeff) :
    Tendsto (fun i => J i (combo (A.osc i).dyn c)) A.grid.tail (𝓝 (combo C.D c)) := by
  simp only [combo, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  exact tendsto_finsetSum _ fun w _ => (includedColumn hp hg w).const_smul _

theorem weakEnergy (hp : Products A C J) {v : ∀ i, (A.H i).E} {u : C.H.E}
    (hv : Tendsto (fun i => J i (v i)) A.grid.tail (𝓝 u)) :
    WeakReadings A.grid.tail (fun i => (A.osc i).dyn.energy.law (v i)) (C.D.energy.law u) := by
  intro f hc hb
  have he : Tendsto (fun i => J i ((A.osc i).dyn.energy.bounded f (v i)))
      A.grid.tail (𝓝 (C.D.energy.bounded f u)) :=
    includedMoving hp [.energy f hc hb] hv
  simpa only [LinearIsometry.inner_map_map, boundedDiag _ hb] using hv.inner (𝕜 := ℂ) he

theorem weakCombinations (hp : Products A C J) (hg : GroundLimits A C J) (c : Coeff) :
    WeakReadings A.grid.tail (fun i => wordLaws (A.osc i).dyn c) (wordLaws C.D c) :=
  weakEnergy hp (includedCombo hp hg c)

theorem weakCoherent (hp : Products A C J) (hg : GroundLimits A C J) (z : Label) :
    WeakReadings A.grid.tail
      (fun i => (A.osc i).dyn.energy.law ((A.osc i).dyn.displaced z))
      (C.D.energy.law (C.D.displaced z)) :=
  weakEnergy hp (v := fun i => (A.osc i).dyn.displaced z) (includedColumn hp hg [.disp z])

end QG.Recognition
