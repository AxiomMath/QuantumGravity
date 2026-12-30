import QG.Cutoffs.Calibration
import QG.Cutoffs.Construction
import QG.Recognition.GraphLimits

/-! Identify all mixed limits from norm comparisons on the finite
runs, checking the target just on single waits of single translates. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {K : ι → Hilbert} {l : Filter ι}
    {U : ∀ i, Unitary (K i) H} {A : ∀ i, Spectrum (K i)} {B : Spectrum H}

theorem graphOfChar [l.IsCountablyGenerated] [l.NeBot] (h : CharLimits A B U l)
    {x y : ∀ i, (K i).E} {v w : H.E}
    (hg : ∀ i, Graph (A i).operator (x i) (y i))
    (hx : Tendsto (fun i => U i (x i)) l (𝓝 v))
    (hy : Tendsto (fun i => U i (y i)) l (𝓝 w)) :
    Graph B.operator v w := by
  have hr (z : H.E) : Tendsto (fun i => carry (U i) 1 z) l (𝓝 z) := by
    simp only [carryApply,one_apply_eq_self,LinearIsometryEquiv.apply_symm_apply]
    exact tendsto_const_nhds
  have hi := calculusLimits h (inverseContinuous continuous_id) (inverseBB continuous_id)
  exact (graphLimitIff (B := A) (L := B) (J := fun i => (U i).toLinearIsometry)
    continuous_id hr hi v w).mpr ⟨x,y,hg,hx,hy⟩

variable {hbar : ℝ} {F : Arrays hbar} {C : Continuum hbar} {J : ∀ i, Unitary (F.H i) C.H}
    {X : ∀ i, Values (F.H i)} {Z : Values C.H}

namespace RawLimit

variable (h : RawLimit F.grid.tail J X Z)
    (hx : ∀ i, Runs (F.osc i).dyn (X i)) (hc : Calibrated C.D Z)
include h hx hc

theorem waits : WaitLimits F C J := by
  intro f t
  let z := waitSample f t
  have ht := (h 1 [.heat 0,.disp 0] {z} isCompact_singleton).tendsto_at (Set.mem_singleton _)
  dsimp only [z] at ht
  simp_rw [fun i => (hx i).calibrated f t, hc f t] at ht
  exact ht

/-- A comparison on undifferentiated finite products already enforces
the true successive domains and continuity on the prescribed continuum. -/
theorem runs : Runs C.D Z := by
  let _ := gridCountable F.grid
  have h₀ := h.waits hx hc
  have ht {n : ℕ} (w : Mixed n) (z : Sample n) :
      Tendsto (fun i => J i (X i n w z)) F.grid.tail (𝓝 (Z n w z)) :=
    (h n w {z} isCompact_singleton).tendsto_at (Set.mem_singleton _)
  constructor
  · intro n z
    exact tendsto_nhds_unique (ht [] z) (h₀.vacuum.congr fun i => by rw [(hx i).start])
  · intro n b w z
    have hv := ht w z
    have hu := ht (b::w) z
    have hg (i) := (hx i).step n b w z
    cases b with
    | energy => exact graphOfChar h₀.energy hg hv hu
    | gen j => exact graphOfChar (h₀.field (labelAt z j)) hg hv hu
    | dir j => exact graphOfChar (h₀.field (z.1 j).2.1) hg hv hu
    | disp j =>
      apply (everywhereGraph _).mpr
      let b := Letter.disp (labelAt z j)
      have hc' (v) : Tendsto (fun i => carry (J i) (letterOp (F.osc i).dyn b) v)
          F.grid.tail (𝓝 (letterOp C.D b v)) := by
        simp only [carryApply]
        exact h₀.strong b v
      have ht' := movingInput (c := 1) (fun i => (carryBound _ _).trans
        (LinearIsometry.norm_toContinuousLinearMap_le _)) hc' hv
      exact tendsto_nhds_unique (ht'.congr fun i => by
        rw [carryAt,(hx i).disp]; rfl) hu
    | heat j =>
      apply (everywhereGraph _).mpr
      have hc' := calculusLimits h₀.energy (flightContinuous (z.1 j).2.2 hbar (z.2 j))
        (flightBorel _ _ _)
      have ht' := movingInput (c := 1) (fun i => (carryBound _ _).trans (flightNorm _ _ _)) hc' hv
      exact tendsto_nhds_unique (ht'.congr fun i => by
        rw [carryAt,(hx i).heat]) hu
  · intro n w K hK
    exact (h n w K hK).continuousOn (Frequently.of_forall fun i =>
      (J i).continuous.comp_continuousOn ((hx i).regular n w K hK))

end RawLimit

variable {c : Constants} {r : Regulator c} {D : Continuum c.hbar}
    {V : Placement r D} {Y : FiniteValues r} {W : Values D.H}

/-- One nonempty rectangle suffices for identification. The subsequent
limits still use every pair of independent shape boxes. -/
theorem StageTests.runs (T : StageTests r D V Y W) (hy : FiniteRuns r Y)
    (hc : Calibrated D.D W) : Runs D.D W :=
  (T.uniform 1 1).runs (F := r.array 1 1 actualLevel)
    (fun i => hy _ _ i.even i.later _) hc

open Construction

variable {p : Plan c}

/-- The only identification of the stage targets needed at the
chosen continuum is on single waits of single displaced vacua. -/
def FiniteData.fromStages (I : FiniteData p) {U : Placement I.regulator D}
    (T : StageTests I.regulator D U I.visits.values W)
    (hc : Calibrated D.D W) : Construction.Approximation c D :=
  I.approximation (T.runs I.fixed.runs hc) T

end QG.Cutoffs
