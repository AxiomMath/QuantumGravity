import QG.Cutoffs.FixedWord
import QG.Cutoffs.ShapedJets

/-! One late finite degree suffices for the uniform comparisons of
products and polarized forms. Here its bounds follow from the finite
coefficient families and the retained coercive form. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

variable {c : Constants}

namespace PaddedData

variable {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)

theorem families (A : Counts) (j : ℕ) :
    ∃ N, ∀ d ≥ N, Even d → ∀ w,
      FiniteFamily (H := oscillatorSpace (A.g+A.s)) c.quantum
        (LinearIsometryEquiv.refl ℂ (Osc (A.g+A.s))) b d w
        (fun θ : Shape j × Shape j => jetList C b (F.basis (boxSite A.hg A.hs θ)) d)
        (fun θ => D.visits.walled (boxSite A.hg A.hs θ) (d,w)) := by
  obtain ⟨σ,hσ,N,hN⟩ := Padding.commonFloor D.stages A j 1
  exact ⟨N,fun d hd he w =>
    ⟨fun θ => ⟨_,_,D.visits.model (boxSite A.hg A.hs θ) d he w⟩,continuousJets F C b hp A j d,
      σ,hσ,fun θ => hN _ rfl (boxSite_mem A.hg A.hs θ) d hd he⟩⟩

theorem imageBounds (k : ℕ) : FiniteBounds D.direct.regulator (D.visits.images k) := by
  intro g s j _ n u K hK N
  let w : Wall := ⟨1,by norm_num⟩
  by_cases h : 0 < g ∧ 0 < s
  · let A : Counts := ⟨g,s,h.1,h.2⟩
    obtain ⟨L,hL⟩ := D.families A j
    let d := 2*(N+L)
    have he : Even d := even_two_mul _
    let _ : Nonempty (Shape j × Shape j) := ⟨clip j 0,clip j 0⟩
    have hw := (hL d (by unfold d; omega) he w).word
      (fun θ => D.visits.runs (boxSite h.1 h.2 θ) d he w) (Nat.add_pos_left h.1 _) hK u
    obtain ⟨M,_,hM⟩ := hw k
    refine ⟨d,by unfold d; omega,he,w,M,fun a hg hs ha z hz => ?_⟩
    subst g s
    obtain ⟨θ,hθ⟩ := ha.represents
    obtain ⟨y,hy,hy'⟩ := hM θ z hz
    have ht := Spectral.graphUnique hy
      ((D.visits.number (boxSite h.1 h.2 θ) d he w k n u).2 z)
    rw [ht] at hy'
    change ‖D.visits.images k (boxSite h.1 h.2 θ) (d,w) n u z‖ ≤ M at hy'
    rwa [show boxSite h.1 h.2 θ = a from hθ] at hy'
  exact ⟨N+N,by omega,⟨N,rfl⟩,w,0,fun a hg hs =>
    (h ⟨hg ▸ a.hg,hs ▸ a.hs⟩).elim⟩

theorem finiteBounds : FiniteBounds D.direct.regulator D.visits.values := by
  intro g s j hj n u K hK N
  obtain ⟨d,hd,he,w,M,hM⟩ := D.imageBounds 0 g s j hj n u K hK N
  refine ⟨d,hd,he,w,M,fun a hg hs ha z hz => ?_⟩
  have ht := (numberOp_zero _ _ _ _).mp ((D.visits.number a d he w 0 n u).2 z)
  rw [← ht]
  exact hM a hg hs ha z hz

end PaddedData
end QG.Cutoffs
