import QG.Approximation.Regulators.LineMatrix
import QG.Approximation.Regulators.SlopeTest

/-! Prepare the permanent list from finitely many continuous real eigenlines, at one rectangle and one eligible shape bound. Only the finite-rank action on the original list is tested. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {c : Constants} {A : Counts} {j k r : ℕ} {d : Levels k}
    {H : Hilbert} {P : WeightedAxes} {F : TestLists} {Z : Cutoffs.Values H}

abbrev unitBasis (c : Constants) (A : Counts) :=
  occupationBasis c.quantum (coordinates (A.g+A.s))

structure Eigenlines (c : Constants) (A : Counts) (j r : ℕ) (d : Levels k)
    (v : Box j j → Fin k → (oscillatorSpace (A.g+A.s)).E) : Prop where
  varies : ∀ i, Continuous fun θ => v θ i
  listed : ∀ θ, Listed (unitBasis c A) (scalarSigns A.g A.s) r d (v θ)

namespace Eigenlines

variable {v : Box j j → Fin k → (oscillatorSpace (A.g+A.s)).E}
    (h : Eigenlines c A j r d v)

include h in
theorem coeff (a : Fin k) (i : Occupation (A.g+A.s)) :
    Continuous fun θ => (unitBasis c A).repr (v θ a) i := by
  simp only [HilbertBasis.repr_apply_apply]
  exact continuous_const.inner (h.varies _)

def list : BandList A :=
  BandList.clipped (r := r) A (fun θ => lineMatrix (unitBasis c A) d (v θ))
    (fun θ => (unitBasis c A).repr (v θ d.base))
    (fun i l => continuous_finsetSum _ fun a _ =>
      (continuous_const.mul (h.coeff a i)).mul (h.coeff a l))
    (h.coeff _) fun θ => (h.listed θ).input
      (line_law (h.listed θ).ortho d.nonneg).choose_spec

theorem benchmark (θ : Box j j) {E : Spectrum (oscillatorSpace (A.g+A.s))}
    (he : LineLaw (v θ) d.val E) :
    h.list.Benchmark c 0 (boxParameters θ) ⟨0,E,v θ d.base⟩ := by
  refine ⟨by simp [bandEnergy,bandSlope],?_,he.positive,?_⟩
  · change _ = bandVector (unitBasis c A) r
      ((unitBasis c A).repr (v (clipBox j j (boxParameters θ)) d.base))
    rw [clipBox_parameters,((h.listed θ).band _).eq_sum]
  rw [h.list.shift_zero]
  change MatrixColumns E.operator _ (lineMatrix _ d (v (clipBox j j (boxParameters θ))))
  rw [clipBox_parameters]
  exact (h.listed θ).columns he

theorem prepare
    (ht : ∀ θ (E : Spectrum (oscillatorSpace (A.g+A.s))), LineLaw (v θ) d.val E →
      ∃ U : Unitary (oscillatorSpace (A.g+A.s)) H,
      ∀ n w, ∀ z ∈ F.bounded c.hbar n w j,
        dist (U (computed c.quantum (P.basis (A.box θ)) (coordinates _)
          ⟨0,E,v θ d.base⟩ n w z)) (Z n w z) ≤ (countDemand j).ε/2) :
    Prepared c P Z F j h.list := by
  intro θ
  obtain ⟨E,he⟩ := line_law (h.listed θ).ortho d.nonneg
  obtain ⟨U,hU⟩ := ht θ E he
  exact ⟨U,_,h.benchmark θ he,hU⟩

end Eigenlines
end QG.Approximation
