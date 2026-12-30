import QG.Cutoffs.TestedLevels

/-! Domain and output witnesses for an arbitrary eligible level on
one site. Every suffix of a product is evaluated on the same input,
including at infinity. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Approximation Spectral

variable {c : Constants} {p : Plan c} {a : Site} {l : Level}
    (I : RadialData p)

theorem RadialData.levelImages (h : allowedAt p.series.threshold a l) (k : ℕ) :
    ∃ Y : Values (p.H a), ∀ n w z, Graph (numberPower I.regulator a k)
      (I.atLevel a l n w z) (Y n w z) := by
  rcases h with rfl | ⟨d,w,hd,_,rfl⟩
  · exact ⟨I.images a k,fun _ => I.graph a k⟩
  · exact ⟨I.visits.images k a (d,w),fun n u => (I.visits.number a d hd w k n u).2⟩

theorem RadialData.levelDamped (h : allowedAt p.series.threshold a l) (k : ℕ) (β : Decay) :
    let B := rootInput c.quantum (p.coordinates a) β.val
    ∃ X Y : Products (p.H a),
      (∀ v, Runs (I.regulator.law a l).dyn (atInput X v) (B v)) ∧
      ∀ n w z v, Graph (numberPower I.regulator a k) (X n w z v) (Y n w z v) := by
  rcases h with rfl | ⟨d,w,hd,_,rfl⟩
  · exact ⟨I.smooth a β,I.damped a β k,I.smoothedRuns a β,I.dampedGraph a β k⟩
  · have he : I.regulator.law a (some (d,w)) = I.visits.walled a (d,w) := by
      rw [Visits.walled,dite_eq_left hd]
      exact siteLaw_even _ _ _ _ _ hd _
    rw [he]
    exact ⟨_,_,I.visits.dampedRuns a hd w β,I.visits.dampedGraph a hd w β k⟩

variable {H : Hilbert} {g s k : ℕ} {hbar ε : ℝ} {hh : 0 < hbar}
    {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {E F : Spectrum H} {q : List ProductLetter} {x y u v z t : H.E}

theorem readProductCost
    (h : ∃ r s, productGraph hh B U E q x r ∧ productGraph hh B U F q y s ∧
      InPower (occupationBasis hh U) k (r-s) ε)
    (hu : productGraph hh B U E q x u) (hv : productGraph hh B U F q y v)
    (hz : Graph (numberOp hh U k) u z) (ht : Graph (numberOp hh U k) v t) :
    dist u v ≤ ε ∧ dist z t ≤ ε := by
  obtain ⟨r,s,hr,hs,hp⟩ := h
  rw [productGraph_unique hr hu,productGraph_unique hs hv] at hp
  rw [dist_eq_norm,dist_eq_norm]
  refine ⟨hp.norm,?_⟩
  rw [InPower,numberScale,shiftLevel_spectrum] at hp
  obtain ⟨_,hg,hn⟩ := hp
  rwa [graphUnique (graphSub hz ht) hg]

end QG.Cutoffs
