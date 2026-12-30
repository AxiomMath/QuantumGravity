import QG.Approximation.FiniteNets.PulseDomain

/-! The two finite preparation problems in Volume I. The matrix approximation takes place on the fixed continuum, before the equal-time tests on large independent rectangles. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {c : Constants} {j k : ℕ} {L : LabelLists}
    {P : WeightedAxes} {A : Snapshot H} {Z : Cutoffs.Values H}

/-- Quantify only over smooth lines that need to be transported. -/
def Compresses (c : Constants) (A : Snapshot H) (Z : Cutoffs.Values H) (L : LabelLists)
    (S : ℂ → Set H.E) :=
  ∀ j : ℕ, 0 < j → ∀ ε > 0, ∃ (k : ℕ) (d : Levels k) (v : Fin k → H.E),
    (∀ i, A.ReadyAt (v i)) ∧ SmallTable A v L j ∧ Orthonormal ℂ v ∧
    (∀ i, v i ∈ S (d.sign i)) ∧
    ∀ n w, ∀ z ∈ L.samples.bounded c.hbar n w j,
      dist (d.run A v (w.map (sampleLetter c.hbar z))) (Z n w z) ≤ ε

abbrev readAt (c : Constants) (P : WeightedAxes) (a : Site) :=
  finiteCut c.quantum (P.basis a) (coordinates _)

def Simulates (c : Constants) (P : WeightedAxes) (A : Snapshot H) (L : LabelLists)
    (j : ℕ) (d : Levels k) (v : Fin k → H.E) :=
  ∀ η > 0, ∃ N : ℕ, ∀ B : Counts, N ≤ min B.g B.s →
    ∃ (r : ℕ) (f : Box j j → Fin k → (oscillatorSpace (B.g+B.s)).E), Eigenlines c B j r d f ∧
      ∀ θ, GramClose η (table (readAt c P (B.box θ)) (f θ) L j) (table A v L j)

theorem prepares_from_grams (hH : ¬FiniteDimensional ℂ H.E)
    {S : ℂ → Set H.E} (hc : Compresses c A Z L S)
    (hs : ∀ j : ℕ, 0 < j → ∀ {k} (d : Levels k) (v : Fin k → H.E), Orthonormal ℂ v →
      (∀ i, v i ∈ S (d.sign i)) → Simulates c P A L j d v) :
    Prepares c P Z L.samples := by
  apply prepares_of_matrices
  intro j hj
  have he := half_pos (half_pos (countDemand j).accuracy)
  obtain ⟨k,d,v,hv,ht,ho,hm,hz⟩ := hc j hj _ he
  obtain ⟨η,hη,hr⟩ := place_lines hH hv ht d he
  obtain ⟨N,hn⟩ := hs j hj d v ho hm η hη
  refine ⟨N,fun B hb => ?_⟩
  obtain ⟨r,f,hf,hg⟩ := hn B hb
  refine ⟨_,hf.prepare ?_⟩
  intro θ E hE
  have hd (i) : (readAt c P (B.box θ)).ReadyAt (f θ i) :=
    (finite_preserved ..).ready ((hf.listed θ).band i).rapid
  obtain ⟨U,hU⟩ := hr (osc_infinite c B) hd (hg θ)
  refine ⟨U,fun n w z h => ?_⟩
  erw [d.computed_run hd hE]
  exact (dist_triangle _ _ _).trans ((add_le_add
    (hU _ (L.accepts h)) (hz _ _ _ h)).trans_eq (add_halves _))

end QG.Approximation
