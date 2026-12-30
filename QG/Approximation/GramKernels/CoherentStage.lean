import QG.Approximation.GramKernels.ApproximateOrbit
import QG.Approximation.GramKernels.PlaneVacuum

/-! Use one active plane for the whole list of regular vectors. The number and size of coherent summands are allowed to depend on the plane. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

variable {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar} {L : LabelLists}
    {l : ℕ → ℕ} {j k : ℕ} {v : Fin k → H.E} {ε : ℝ}

structure Expansion (V : ActivePlane) (D : Dynamics H c.hbar) (k : ℕ) where
  count : Fin k → ℕ
  shift : ∀ i, Fin (count i) → PhaseSpace V.dim
  coeff : ∀ i, Fin (count i) → ℂ
  origin : ∀ i, Fin (count i) → H.E
  regular : ∀ i a, origin i a ∈ regularSet D.energy

namespace Expansion

variable {V : ActivePlane} (E : Expansion (c := c) V D k)

def ground (i) (a : Fin (E.count i)) := V.average D (E.origin i a)

def mode (i) (a : Fin (E.count i)) := V.jump D (E.shift i a) (E.ground i a)

def sum (i : Fin k) := ∑ a, E.coeff i a • E.mode i a

theorem mode_regular (ha : SmoothActions D D.energy) (hg : ExpGrowth D) (i a) :
    E.mode i a ∈ regularSet D.energy :=
  V.jump_regular D (smooth_preserved ha) (V.average_regular D ha hg (E.regular i a)) _

theorem sum_regular (ha : SmoothActions D D.energy) (hg : ExpGrowth D) (i) :
    E.sum i ∈ regularSet D.energy := regular_sum (E.mode_regular ha hg i) _

theorem overlap (hs : D.S.sigma = sigma)
    (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (h₀ : ∀ x, pushLabel D 0 x = x) (i a j b w) :
    ⟪E.ground i a,V.jump D w (E.ground j b)⟫_ℂ =
      (weightG c.hbar w : ℂ) * ⟪E.ground i a,E.ground j b⟫_ℂ :=
  V.vacuum D hs hc h₀ _ _ w

end Expansion

theorem active_stage {C : Continuum c.hbar} {v : Fin k → C.H.E}
    (a : PricedLists (c := c) C.D L l) (ha : SmoothActions C.D C.D.energy)
    (hg : ExpGrowth C.D) (j : ℕ) (hv : ∀ i, v i ∈ regularSet C.D.energy) (he : 0 < ε) :
    ∃ (V : ActivePlane) (E : Expansion (c := c) V C.D k),
      (∀ z ∈ L.pool j, dist (pairL2 (V.pr z)) (pairL2 z) ≤ ε) ∧
      ∀ i w, L.tested j w →
        dist ((current C.D).act (w.map (Pulse.relabel V.pr)) (E.sum i))
          ((current C.D).act w (v i)) ≤ ε := by
  obtain ⟨V,p,δ,hδ,hv',hp⟩ := a.plane j hv he
  choose r y b u hu ht using fun i =>
    V.approx (D := C.D) C.skew C.strong C.zeroLabel ha hg (hv i) p hδ
  let E : Expansion (c := c) V C.D k := ⟨r,y,b,u,hu⟩
  exact ⟨V,E,hv',fun i => hp i _ (E.sum_regular ha hg i) (ht i)⟩

end QG.Approximation
