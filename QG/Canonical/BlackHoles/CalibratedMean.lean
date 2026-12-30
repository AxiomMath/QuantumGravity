import QG.Canonical.BlackHoles.AbsoluteMean
import QG.Canonical.BlackHoles.Exterior

/-! Volumes I and V · The choice of control precedes the annular probes and the observation
marks. -/

noncomputable section
open Filter
namespace QG.Canonical.BH.Calibration
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Composite

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (l : Ladder) (p : Prior) (B : System w f J F)

/-- Use the fitted centre on compact forward intervals. On the two rapid
slabs test both the common fitted solution and the classical continuation. -/
def pairReadings (i : Bool) : Prop :=
  let A := (B.pair.ref i).evolution
  let a := A.launch 8
  ∃ M : ∀ s, Setting p l w A s, checked l p w A M ∧
    ∀ g, Annular g → ∀ ε > (0 : ℝ),
      (∀ I : Set ℝ, IsCompact I → ∀ᶠ R in atTop, ∀ t ∈ I, a ≤ t →
        Absolute ((M a).control (l.index R)) R t
          (B.fitModel.path R (A.y a) (t-a)) g ε) ∧
      ∀ᶠ R in atTop, ∀ u ∈ Set.Icc 0 (2 * activation B.clock.s R / R),
        let D := (M a).control (l.index R)
        Absolute D R (a+u) (B.Y.path.z i R u) g ε ∧ Absolute D R (a+u) (A.y (a+u)) g ε

/-- At fixed width the observations are uniform over the compact family,
launch parameters and forward marks. Use the orbit in RegularTestsAt. -/
def atlasReadings {D : Set ScalarModel.BH.Shape} (a : Atlas D J) : Prop :=
  ∀ δ h,
    let A := fun (P : ScalarModel.BH.Shape) (hP : P ∈ D) => (a.ref δ h P hP).evolution
    ∃ M : ∀ P hP s, Setting p l w (A P hP) s,
      (∀ P hP, checked l p w (A P hP) (M P hP)) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 4 → ∀ I : Set ℝ, IsCompact I →
        ∀ g, Annular g → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ P hP, ∀ b ∈ K, ∀ t ∈ I,
          let s := (A P hP).launch b
          s ≤ t → Absolute ((M P hP s).control (l.index R)) R t
            (B.fitModel.path R ((A P hP).y s) (t-s)) g ε

variable {l p B}

theorem pairReadings.original {i : Bool} (h : pairReadings l p B i) :
    measurements l p w (B.pair.ref i).evolution := by
  obtain ⟨M, tests, _⟩ := h
  exact ⟨M, tests⟩

theorem atlasReadings.original {D : Set ScalarModel.BH.Shape} {a : Atlas D J}
    (h : atlasReadings l p B a) (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 a.d) (P : ScalarModel.BH.Shape)
    (hP : P ∈ D) : measurements l p w (a.ref δ hδ P hP).evolution := by
  obtain ⟨M, tests, _⟩ := h δ hδ
  exact ⟨M P hP, tests P hP⟩

end QG.Canonical.BH.Calibration
