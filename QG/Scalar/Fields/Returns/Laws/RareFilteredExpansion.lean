import QG.Scalar.Fields.Returns.Laws.RareFilterGraph
import QG.Scalar.Fields.Returns.Laws.RareLeading

/-! The rare charge law from the exact filtered off-vacuum expansion. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c}

/-- The two-filter exit expansion implies the uniform Rare law. The graph rate in
the expansion concerns the displayed filtered pair and the comoving single term.
The cost of replacing the filtered pair by its unfiltered limit follows from the
two-filter half-order graph convergence. -/
theorem rare_of_filtered_rated_expansion (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (d : History) (hd : closing c d)
    {r : Amp} (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r))
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {v : x.H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector r)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    (cA cG : ℕ → Space3 × Space3 → ℝ)
    (hA : ∀ n, Measurable (cA n)) (hG : ∀ n, Measurable (cG n))
    (hbA : ∀ n, ∀ᵐ z ∂volume, ‖cA n z‖ ≤ 1) (hbG : ∀ n, ∀ᵐ z ∂volume, ‖cG n z‖ ≤ 1)
    (hlA : ∀ᵐ z ∂volume, Tendsto (fun n => cA n z) atTop (𝓝 1))
    (hlG : ∀ᵐ z ∂volume, Tendsto (fun n => cG n z) atTop (𝓝 1))
    (X : ℕ → x.H.E)
    (hsingle : ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ y,
        Graph (x.F.energy.power (j / 2)) (X n - (countScale L b n : ℂ) • v) y ∧
          ‖y‖ ≤ B n * |countScale L b n|)
    (herror : ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ (C : ℝ) (E : ℕ → ℝ),
      subpower atTop L E 0 ∧ ∀ᶠ n in atTop, ∃ z q : ℂ, ‖q‖ = 1 ∧ ∃ uL : x.H.E,
        (S.wave 2 uL =ᵐ[volume] filteredRarePairSector c d (cA n) (cG n)) ∧
        (∀ m, m ≠ 2 → S.wave m uL =ᵐ[volume] 0) ∧ ∃ y,
          let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
          let s := countScale L b n
          Graph (x.F.energy.power (j / 2)) (q • V - z • x.F.o - (X n + (b n : ℂ) • uL)) y ∧
            ‖y‖ ≤ C * s ^ 2 + E n * (|b n| / L n + b n ^ 2 + |b n| * s)) :
    Rare w d r L b := by
  obtain ⟨u, hu, hu₀⟩ := exists_rarePairVector S c d hd
  choose U hU hU₀ using fun n => exists_filteredRarePairVector S c d hd (hA n) (hG n) (hbA n) (hbG n)
  apply rare_of_rated_expansion w S hF d hd hr he L b hsmall hs hv hv₀ hu hu₀
  intro j hj
  obtain ⟨F, hFgraph, hFlim⟩ :=
    filteredRarePair_energy_graph_tendsto S c d hd hj cA cG hA hG hbA hbG hlA hlG U u hU hU₀ hu hu₀
  obtain ⟨B, hB, hX⟩ := hsingle j hj
  obtain ⟨C, E, hE, herr⟩ := herror j hj
  refine ⟨C, E, (fun n => ‖F n‖), B, hE, by simpa only [norm_zero] using hFlim.norm, hB, ?_⟩
  filter_upwards [herr, hX] with n hn hXn
  obtain ⟨z, q, hq, uL, huL, huL₀, y, hy, hyb⟩ := hn
  obtain ⟨yX, hyX, hyXb⟩ := hXn
  have hUeq : uL = U n := by
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      exact huL.trans (hU n).symm
    · exact (huL₀ m hm).trans (hU₀ n m hm).symm
  subst uL
  let P := x.F.energy.power (j / 2)
  have hP : Graph P (U n - u) (F n) := by
    unfold P
    rw [hF]
    exact hFgraph n
  have hPb : Graph P ((b n : ℂ) • (U n - u)) ((b n : ℂ) • F n) :=
    graphMem.mpr (P.graph.smul_mem (b n : ℂ) (graphMem.mp hP))
  have hyPlus := graphMem.mpr (P.graph.add_mem (graphMem.mp hy) (graphMem.mp hPb))
  have hyTotal := graphMem.mpr (P.graph.add_mem (graphMem.mp hyPlus) (graphMem.mp hyX))
  refine ⟨z, q, hq, y + (b n : ℂ) • F n + yX, ?_, ?_⟩
  · convert hyTotal using 1
    simp only [smul_sub]
    abel
  · calc
      _ ≤ (‖y‖ + ‖(b n : ℂ) • F n‖) + ‖yX‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C * countScale L b n ^ 2 +
          E n * (|b n| / L n + b n ^ 2 + |b n| * countScale L b n)) +
          ‖F n‖ * |b n| + B n * |countScale L b n| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm |b n|]
        exact add_le_add (add_le_add hyb le_rfl) hyXb

end QG.Scalar.Fields
