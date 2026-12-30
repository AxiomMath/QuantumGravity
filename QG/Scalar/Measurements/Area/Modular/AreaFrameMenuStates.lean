import QG.Scalar.Measurements.Area.Modular.AreaFrameAction
import QG.Scalar.Measurements.Area.Modular.AreaFrameEntropy
import QG.Scalar.Measurements.Area.Modular.AreaFrameMenu
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness

/-! Literal physical menu states and their reductions on one frame sequence. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.AreaSource QG.Recognition QG.Witness
open scoped ENNReal

namespace QG.Scalar.Laboratory

open private finiteNormalMixture from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness
open private menuWeight_nonneg menuWeight_sum from QG.Scalar.Measurements.Area.Modular.AreaFrameMenu

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

/-- The blank, the pure displaced entries, and their physical mixture exist
together with an exhausting frame sequence. On every physical frame sequence
the entries have the blank entropy, and their positive-weight relative
entropies against its common mixture restriction obey the menu bound. -/
theorem physicalMenu_states (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    {L : ℝ} (hL : 0 < L) {m : ℕ} (Y : Fin m → Profile)
    (hY : ∀ i, chosen S (Y i) ∧ smoothList (Y i) I.range)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i) (hpSum : (∑ i, p i) ≤ 1) :
    ∃ entry : Option (Fin m) → State x.H, ∃ ρ : State x.H,
      (∀ A, (entry none).read A = ev x.o A) ∧
      (∀ i, displaced w B L (Y i) (entry (some i))) ∧
      (∀ A, ρ.read A = ∑ i, menuWeight p i * (entry i).read A) ∧
      (∃ F, physicalFrames w B S L F) ∧
      ∀ F, physicalFrames w B S L F →
        ∃ (r : ∀ n, State (F.space n)) (z : Option (Fin m) → ∀ n, State (F.space n)),
          Restriction F ρ r ∧ (∀ i, Restriction F (entry i) (z i)) ∧
          (∀ i n, vonNeumann (z i n) = vonNeumann (z none n)) ∧
          ∀ i, 0 < menuWeight p i → ∀ n,
            relative (z i n) (r n) ≤ ENNReal.ofReal (Real.log (menuWeight p i)⁻¹) := by
  let o := Density.pure x.o (Cutoffs.vacuumNorm x.D)
  let U (i : Fin m) := w.W (dilate L (B.test (Y i)))
  let entry : Option (Fin m) → State x.H
    | none => o
    | some i => Density.pure (U i x.o) ((U i).norm_map x.o |>.trans (Cutoffs.vacuumNorm x.D))
  have hω : ∀ A, (entry none).read A = ev x.o A := pureRead _ _
  have hEntry (i : Fin m) : displaced w B L (Y i) (entry (some i)) := pureRead _ _
  obtain ⟨ρ, hρ⟩ := finiteNormalMixture entry (menuWeight p)
    (menuWeight_nonneg hp hpSum) (menuWeight_sum p)
  refine ⟨entry, ρ, hω, hEntry, hρ.2.2, physicalFrames_exists w B S hL, fun F hF => ?_⟩
  obtain ⟨r, z, hr, hz, hRel⟩ := sameFrame_menuRestrictions F entry ρ hp hpSum hρ.2.2
  exact ⟨r, z, hr, hz, fun i => by
    cases i with
    | none => intro n; rfl
    | some i =>
      exact physicalFrames_displaced_vonNeumann w B S hL F hF (Y i) (hY i).2 (hY i).1
        (entry none) (entry (some i)) hω (hEntry i) (z none) (z (some i)) (hz none) (hz (some i)),
    hRel⟩

end QG.Scalar.Laboratory
