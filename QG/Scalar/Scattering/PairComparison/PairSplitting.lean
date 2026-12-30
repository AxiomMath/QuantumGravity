import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection

/-! Select the physical splitting with the single-particle estimate on
every compatible registered pair cut. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Scattering.RadialRegistration

open ScalarModel Boson Fields Witness Canonical.RadialDelay
open QG.Approximation QG.Scalar.Integration.RegisteredSplitting

/-- The original stage selection also pays the single-particle floor.
The transport uses the same splitting map as the residues and ends. -/
theorem exists_pairSplitting (c : Constants) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : WickVertexCubeFamily N, ∃ first : ℕ, 3 < first ∧
      ∀ j₀ ≥ first, ∀ W : Windows, StageBound c W j₀ →
        ∃ Z : Choice c C q ε j₀ W,
          ∀ (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
            (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)
            (p : Packets (QG.Scalar.Integration.finalCut F plan o)), SingleTransport p Z.inner.map := by
  obtain ⟨N, C, j, hj, hChoice⟩ := exists_choice c q hε
  obtain ⟨d₀, _, hTransport⟩ := SplittingWindows.singleTransport C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 c
  obtain ⟨i, _, hStage⟩ := exists_minimum (c := c) d₀
  refine ⟨N, C, max j i, hj.trans_le (le_max_left _ _), ?_⟩
  intro j₀ hj₀ W hW
  obtain ⟨Z⟩ := hChoice j₀ ((le_max_left _ _).trans hj₀) W hW
  obtain ⟨d, hd, hStart⟩ := hStage j₀ ((le_max_right _ _).trans hj₀) W hW
  have hdZ : d₀ ≤ Z.window.d :=
    hd.trans ((hStart Z.window.d).mpr ((Z.scheduled.start Z.window.d).mp le_rfl))
  refine ⟨Z, ?_⟩
  intro F P m plan o p
  exact hTransport Z.window hdZ p completedSectors rfl Z.inner.map Z.rotation

end QG.Scalar.Scattering.RadialRegistration
