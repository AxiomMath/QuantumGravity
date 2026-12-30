import QG.Cutoffs.Coercive
import QG.Cutoffs.Construction

/-! Norm convergence of the raw resolvents and of the minimizing
projections, including arbitrary strength sequences. -/

noncomputable section
open Filter InnerProductSpace
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction

variable {H : Hilbert} {hbar : ℝ} {D E : Dynamics H hbar}

theorem projectionDistance (hd : D.simple) (he : E.simple) :
    dist (groundProjection D) (groundProjection E) ≤ 2 * dist D.S.vacuum E.S.vacuum := by
  have h (A : Dynamics H hbar) (hs : A.simple) :
      groundProjection A = rankOne ℂ A.S.vacuum A.S.vacuum :=
    ContinuousLinearMap.ext (lineProjection hs)
  rw [h D hd,h E he]
  apply (rankDistance _ _ _ _ (vacuumNorm E)).trans
  rw [vacuumNorm,one_mul,two_mul]

namespace FiniteData
variable {c : Constants} {p : Plan c} (I : FiniteData p)

theorem normResolvent (a : Site) :
    Tendsto (fun m => resolvent (I.regulator.law a (some m))) (degreeTail a p.series)
      (𝓝 (resolvent (I.regulator.law a none))) := by
  obtain ⟨C,hC,h⟩ := walledNumber (r := I.regulator) (a := a)
    (I.layers a).jets (I.layers a).radial 1
  exact normResolventOfNumber c.quantum (p.coordinates a)
    (I.degree.resolvents a) (I.degree.compact a) hC h

/-- One degree threshold works for the whole box, even when the
box radius exceeds the assigned index. -/
theorem projectionsOnBox (g s j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d → ∀ w,
      dist (groundProjection (I.regulator.law a (some (d,w))).dyn)
        (groundProjection (I.regulator.law a none).dyn) < ε := by
  let z : Sample 0 := (fun i => Fin.elim0 i,0)
  obtain ⟨N,hN⟩ := I.fixed.blocks.box g s j hj 0 [] {z} isCompact_singleton (half_pos hε)
  let S := I.visits.schedule
  refine ⟨max N (S.cut (max (S.index g s) j)),fun a hg hs ha d hd he w => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd
  subst g s
  have ht := (I.fixed.trials.finite a j hj ha d he h₂ w).1
  have hm : p.series.threshold a.g a.s ≤ d := by
    rw [← S.threshold _ _ a.hg a.hs]
    exact (S.grows.monotone (le_max_left _ _)).trans h₂
  obtain ⟨hi,_,hl⟩ := I.site a
  have hu := hN a rfl rfl ha d h₁ he w z rfl
  rw [hl.1.start, (I.fixed.runs a d he hm w).start, dist_comm] at hu
  exact (projectionDistance ht.simple hi).trans_lt (by linarith)

theorem normProjection (a : Site) :
    Tendsto (fun m => groundProjection (I.regulator.law a (some m)).dyn) (degreeTail a p.series)
      (𝓝 (groundProjection (I.regulator.law a none).dyn)) := by
  obtain ⟨j,hj,ha⟩ := someBox a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := I.projectionsOnBox a.g a.s j hj hε
  exact degreeEventually.mpr ⟨N,fun d hd h _ => hN a rfl rfl ha d hd h⟩

end FiniteData
end QG.Cutoffs
