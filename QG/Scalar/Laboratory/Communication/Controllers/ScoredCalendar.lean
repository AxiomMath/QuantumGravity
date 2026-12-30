import QG.Scalar.Laboratory.Communication.Controllers.Preplacement
import QG.Scalar.Laboratory.Controls.LabApertureTail

/-! One slow calendar preserves all the preplacement tests and both
actual score estimates on the selected aperture. -/

noncomputable section

open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Canonical

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

/-- Choose the width and mesh before the dimension and radius. -/
theorem exists_budget_below (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ b : Budget k, b.width ≤ ξ := by
  have hδ : 0 < tolerance k := by unfold tolerance linkCount; positivity
  have hp := lt_min hξ hδ
  obtain ⟨steps,hm,hr⟩ := exists_steps (k := k) hp
  exact ⟨⟨_,hp,min_le_right _ _,steps,hm,hr,1,0⟩,min_le_left _ _⟩

/-- The full counted score domain uses the aperture already selected by
the compact tests. Its dimension is needed only on the active tail. -/
def Scored {j d : ℕ} (Z : Aperture w j d) (C : ℝ) : Prop :=
  readBounds Z C ∧ ∀ z : Readings d, radiusSq z ≤ Z.R ^ 2 →
    (∃ u, liftScores Z z false u ∧ CarrierInput (physicalS j) (physicalS j * carrier j) C u) ∧
    ∀ y : Readings d, radiusSq y ≤ Z.R ^ 2 →
      ∀ ε ≥ (0 : ℝ), ∃ v, liftScores Z (y-z) true v ∧ RestartInput (physicalS j) ε v

/-- Score the apertures selected by the compact tests on a supplied calendar. -/
theorem Calendar.scored (D : Calendar) (b : ∀ k, Budget k)
    (test : ∀ (k j : ℕ), Budget k → ∀ d : ℕ, Aperture w j d → Prop)
    (hD : ∀ᶠ j in atTop, (b (D.stage j)).ready j ∧ ∃ (d : ℕ) (Z : Aperture w j d),
      pricedMesh Z (linkCount (D.stage j)) (graphOrder (D.stage j))
        (b (D.stage j)).steps (b (D.stage j)).width ∧
      test (D.stage j) j (b (D.stage j)) d Z) :
    ∀ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      let k := D.stage j
      (b k).ready j ∧ ∃ (d : ℕ) (Z : Aperture w j d),
        pricedMesh Z (linkCount k) (graphOrder k) (b k).steps (b k).width ∧
        test k j (b k) d Z ∧ Scored Z C := by
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hD
  let d (j : ℕ) := if hj : j₀ ≤ j then (hj₀ j hj).2.choose else 0
  let P (j : ℕ) (Z : Aperture w j (d j)) := test (D.stage j) j (b (D.stage j)) (d j) Z
  have hMesh : ∀ᶠ j in atTop, ∃ Z : Aperture w j (d j),
      pricedMesh Z (linkCount (D.stage j)) (D.q j) (b (D.stage j)).steps
        (b (D.stage j)).width ∧ P j Z := by
    filter_upwards [eventually_ge_atTop j₀] with j hj
    have hd : d j = (hj₀ j hj).2.choose := dite_eq_left hj
    dsimp only [P]
    rw [hd]
    exact (hj₀ j hj).2.choose_spec
  intro C hC
  have hScores := QG.Scalar.Laboratory.eventually_installedApertureInputs
    (n := fun j => linkCount (D.stage j)) (q := D.q)
    (steps := fun j => (b (D.stage j)).steps) (ξ := fun j => (b (D.stage j)).width)
    P hMesh D.q_top hC
  filter_upwards [hD,hScores] with j hj hScores
  obtain ⟨Z,hPrice,hTest,hRead,hBoth⟩ := hScores
  exact ⟨hj.1,d j,Z,hPrice,hTest,hRead,hBoth⟩

/-- Select the stages using their entire readiness conditions before
the supports and projections. Both prices hold for the same measured Z. -/
theorem exists_scored_calendar
    (test : ∀ (k j : ℕ), Budget k → ∀ d : ℕ, Aperture w j d → Prop)
    (hTest : ∀ᶠ k : ℕ in atTop, ∃ b : Budget k, ∀ᶠ j : ℕ in atTop,
      ∃ (d : ℕ) (Z : Aperture w j d),
        pricedMesh Z (linkCount k) (graphOrder k) b.steps b.width ∧ test k j b d Z) :
    ∃ (b : ∀ k, Budget k) (D : Calendar), ∀ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      let k := D.stage j
      (b k).ready j ∧ ∃ (d : ℕ) (Z : Aperture w j d),
        pricedMesh Z (linkCount k) (graphOrder k) (b k).steps (b k).width ∧
        test k j (b k) d Z ∧ Scored Z C := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hTest
  let b (k : ℕ) : Budget k := if hk : k₀ ≤ k then (hk₀ k hk).choose
    else (exists_budget_below k zero_lt_one).choose
  let ready (j k : ℕ) : Prop := ∃ (d : ℕ) (Z : Aperture w j d),
    pricedMesh Z (linkCount k) (graphOrder k) (b k).steps (b k).width ∧ test k j (b k) d Z
  have hReady : ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ready j k := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    simp only [ready, b, dite_eq_left hk]
    exact (hk₀ k hk).choose_spec
  obtain ⟨D,hD⟩ := exists_calendar b ready hReady
  exact ⟨b, D, D.scored b test hD⟩

end QG.Scalar.Measurements.Laboratory
