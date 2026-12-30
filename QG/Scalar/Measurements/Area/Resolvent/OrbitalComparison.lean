import QG.Scalar.Measurements.Area.Resolvent.OrbitalInterior
import QG.Scalar.Measurements.Area.Resolvent.Window
import QG.Scalar.Measurements.Area.Resolvent.WindowUpper

/-! The resolvent comparison for the prescribed marked inverse. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.Cone
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {I : Band}

/-- The signed physical orbits give the mixed lower cost and the ground
upper cost through the prescribed window. -/
theorem markedOrbit_costWindow (w : Field x) (B : FlatInverse e Barriers.modes I) (S : Set Species)
    (A : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (hB : B.inverse = (markedModeInverse c I).inverse)
    {Y : Profile} (hYS : chosen S Y) (hY : smoothList Y I.range) (t d : ℝ) (hd : 1 ≤ d) :
    MixedCostLower w B S Y ∧
      ∀ j : ℕ, ∃ M > (0 : ℝ), ∀ᶠ L in atTop, ∀ σ ω,
        displaced w B L Y σ → (∀ X, ω.read X = ev x.o X) →
        (∫⁻ s in Ioc 0 (physicalWindowUpperCutoff d L), costDensity (intervalAlgebra w B S L) σ ω s) ≤
          ENNReal.ofReal (2*Real.pi/c.hbar * modular I Y + M*(1+Real.log L)^(-(j:ℤ))) := by
  obtain ⟨u, hDensity, hMoment, hCost, _⟩ := exists_modeLogitDisplacement B t hY
  let f (r : ℝ) := physicalOrbit B t hY (some (false, r))
  let h (r : ℝ) := physicalOrbit B t hY (some (true, r))
  have hTest {Z : Profile} (hZ : smoothList Z I.range) :
      B.test Z = physicalOrbit B t hZ none := by
    rw [Canonical.Null.FlatInverse.test, hB, physicalOrbit_initial]
  have hfI (L : ℝ) (hL : 0 < L) (r : ℝ) :
      unitaryOp (w.W (dilate L (f r))) ∈ intervalAlgebra w B S L :=
    physicalOrbit_interior_mem w B t hB hY hYS hL r
  have hhE (r : ℝ) (Z : Profile) (_ : chosen S Z) (hZ : smoothList Z I.range) :
      (pairAmp (h r) (B.test Z)).im = 0 := by
    change (pairAmp (physicalOrbit B t hY (some (true, r))) (B.test Z)).im = 0
    rw [Canonical.Null.FlatInverse.test, hB]
    exact physicalOrbit_exterior_pair B t r hY hZ
  have hLabel (i : Option (Bool × ℝ)) : orbitLabels (B.test Y) f h i = physicalOrbit B t hY i := by
    cases i with
    | none => exact hTest hY
    | some br => rcases br with ⟨side, r⟩; cases side <;> rfl
  have hGram (i j : Option (Bool × ℝ)) :
      ⟪ampLp (orbitLabels (B.test Y) f h i), ampLp (orbitLabels (B.test Y) f h j)⟫_ℂ =
        ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u j)⟫_ℂ := by
    rw [hLabel, hLabel]
    exact physicalOrbit_gram B t hY u hDensity i j
  have hCost' : (∫ s in Ioi 0, ordinaryWindowDensity B t u s) = 2*Real.pi/c.hbar * modular I Y := by
    simpa only [ordinaryWindowDensity, one_div] using hCost
  have hf := physicalOrbit_bounds B t hY false
  have hh := physicalOrbit_bounds B t hY true
  exact ⟨mixedCostLower_of_orbits w B S A T b hBoundary hAssigned hYS hY t u f h hf hh hfI hhE
    hGram hMoment hCost', groundCost_through_window w B S A T b hBoundary hAssigned hYS hY t u f h
      hf hh hfI hhE hGram hMoment hCost' d hd⟩

/-- The physical tail above the window cutoff extends the ground upper
bound to the whole positive resolvent axis. -/
theorem markedOrbit_costs (w : Field x) (B : FlatInverse e Barriers.modes I) (S : Set Species)
    (A : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    (hB : B.inverse = (markedModeInverse c I).inverse)
    {Y : Profile} (hYS : chosen S Y) (hY : smoothList Y I.range) (t d : ℝ) (hd : 1 ≤ d)
    (hTail : ∀ j : ℕ, ∃ K ≥ (0 : ℝ), ∀ᶠ L in atTop, ∀ σ ω,
      displaced w B L Y σ → (∀ X, ω.read X = ev x.o X) →
      (∫⁻ s in Ioi (physicalWindowUpperCutoff d L), costDensity (intervalAlgebra w B S L) σ ω s) ≤
        ENNReal.ofReal (K*(1+Real.log L)^(-(j:ℤ)))) :
    MixedCostLower w B S Y ∧ GroundCostUpper w B S Y := by
  obtain ⟨hMixed, hWindow⟩ := markedOrbit_costWindow w B S A T b hBoundary hAssigned hB hYS hY t d hd
  exact ⟨hMixed, groundCostUpper_of_window w B S Y d hWindow hTail⟩

end QG.Scalar.Measurements.Area.Resolvent
