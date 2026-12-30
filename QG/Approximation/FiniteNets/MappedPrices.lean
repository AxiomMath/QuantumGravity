import QG.Approximation.FiniteNets.GradeBridge
import QG.Approximation.FiniteNets.ShearPrices

/-! Pull a letter back, pay on the original graphs, then push its image to the prescribed graph. Both estimates on the composite are used. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open QG.Witness

variable {c : Constants} {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m)

theorem push_trans (z : Label) (x : b.H.E) :
    pushLabel h.dynamics z x = m.field (pushLabel b.continuum.D z (m.field.symm x)) := rfl

theorem read_trans (a : Priced b.continuum.D)
    (s : Preserved (current h.dynamics) (regularSet h.dynamics.energy)) (z : Label)
    {x : b.H.E} (hx : x ∈ regularSet h.dynamics.energy) :
    readLabel h.dynamics z x = m.field (readLabel b.continuum.D z (m.field.symm x)) := by
  have ht := (transportGraph (carried m.field (b.laws.field z)) Recognition.freqMeas _ _).mp
    (read_graph a.stable (regular_inverse h hx) z)
  rw [m.field.apply_symm_apply] at ht
  exact graphUnique (read_graph s hx z) ht

theorem prices_trans (a : Priced b.continuum.D)
    (s : Preserved (current h.dynamics) (regularSet h.dynamics.energy)) : Priced h.dynamics := by
  refine ⟨s,fun p => ?_⟩
  obtain ⟨p',M,hM,hm⟩ := grade_forward h p
  obtain ⟨q,l,hq⟩ := a.costs p'
  obtain ⟨r,N,hN,hn⟩ := grade_backward h q
  refine ⟨r,l,fun R hR => ?_⟩
  obtain ⟨C,hC⟩ := hq R hR
  have hc := zero_le_one.trans hC.one
  refine ⟨max 1 (M*C*N),le_max_left ..,fun z hz x hx => ?_,fun z x hx => ?_⟩
  · have hy := regular_inverse h hx
    rw [push_trans]
    have hu : now (current b.continuum.D) (.move z) (m.field.symm x) ∈
        regularSet b.boundary.fock.energy := a.stable.act hy [.move z]
    erw [now_move] at hu
    refine (hm _ hu).trans ?_
    refine (mul_le_mul_of_nonneg_left ((hC.move z hz _ hy).trans
      (mul_le_mul_of_nonneg_left (hn x hx) hc)) hM.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (grade_nonneg ..)
  have hy := regular_inverse h hx
  rw [read_trans h a s z hx]
  refine (hm _ (a.stable.act hy [.field z])).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hC.field z _ hy).trans
    (mul_le_mul_of_nonneg_left (hn x hx) (by positivity))) hM.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right ..) (norm_nonneg _)) (grade_nonneg ..))
  change M * (C * ‖gauge l z‖ * (N * grade h.dynamics.energy r x)) ≤ _
  exact le_of_eq (by ring)

theorem prescribed_priced {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m) : Priced h.dynamics :=
  prices_trans h (free_priced c) (smooth_preserved (prescribedActions h))

end QG.Approximation
