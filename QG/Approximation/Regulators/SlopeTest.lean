import QG.Approximation.Regulators.SmallSlope
import QG.Approximation.Regulators.CountPlacement

/-! The continuum preparation may use a positive finite matrix with zero exterior and a specified realization. Introduce the positive slope once, uniformly on the entire comparison box. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {A : Counts} {c : Constants} {H : Hilbert} {P : WeightedAxes} {Z : Cutoffs.Values H}
    {F : TestLists} {j : ℕ} {I : BandList A}

/-- One particular realization of the initial matrix suffices. All hypotheses concern
finite-rank energies with no added exterior term. -/
def Prepared (c : Constants) (P : WeightedAxes) (Z : Cutoffs.Values H) (F : TestLists)
    (j : ℕ) {A : Counts} (I : BandList A) :=
  ∀ θ : Box j j, ∃ (U : Unitary (oscillatorSpace (A.g+A.s)) H)
      (y : Outcome (oscillatorSpace (A.g+A.s))),
    I.Benchmark c 0 (boxParameters θ) y ∧
    ∀ n w, ∀ z ∈ F.bounded c.hbar n w j,
      dist (U (computed c.quantum (P.basis (A.box θ)) (coordinates _) y n w z))
        (Z n w z) ≤ (countDemand j).ε / 2

theorem Prepared.raise (h : Prepared c P Z F j I) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U, BandTest c P Z F j I δ U := by
  choose U y hy he using h
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ (countDemand j).ε :=
    (eventually_le_nhds (countDemand j).accuracy).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hd,hs',hδ⟩ := (hp.and (hs.and
    (I.small_slope c j (largeTest j) (half_pos (countDemand j).accuracy)))).exists
  refine ⟨δ,hd,U,hs',fun θ x hx n w z hz => ?_⟩
  have hh := hδ θ x _ hx (hy θ)
  obtain ⟨u,v,hu,hv,hb⟩ := hh.ground (P.basis (A.box θ)) _
    (by rw [List.length_map]; exact hz.2.1) (sample_bounded _ hz.2.2 w)
  have hn := he θ n w z hz
  erw [computed_eq hv] at hn
  erw [computed_eq hu,← add_halves (countDemand j).ε]
  exact (dist_triangle _ _ _).trans (add_le_add
    ((U θ).isometry.dist_eq u v |>.trans_le (dist_eq_norm_sub u v |>.trans_le hb.norm)) hn)

theorem prepares_of_matrices
    (h : ∀ j : ℕ, 0 < j → ∃ N : ℕ, ∀ A : Counts, N ≤ min A.g A.s →
      ∃ I : BandList A, Prepared c P Z F j I) :
    Prepares c P Z F := by
  intro j hj
  obtain ⟨N,hn⟩ := h j hj
  refine ⟨N,fun A ha => ?_⟩
  obtain ⟨I,hI⟩ := hn A ha
  exact ⟨I,hI.raise⟩

end QG.Approximation
