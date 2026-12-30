import QG.Scalar.Integration.LocalTests.RegisteredHitBand
import QG.Scalar.Integration.LocalTests.RegisteredHitExpansion

/-! The physical hit projection depends on the mode span. The same distance threshold
covers the compact lists of `sp:I:qu:continuation`. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)
open RegisteredSplitting.ColourSeries (bandSpace)
open Canonical.RadialDelay (Bump)
open private bandInclusion from QG.Scalar.Integration.LocalTests.RegisteredNearbyBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- No orthogonality constraints on the other n−16 factors. -/
def occupiedProducts (F : Submodule ℂ HitLeg) (n : ℕ) : Submodule ℂ (HitTuple n) :=
  (Submodule.span ℂ {u | ∃ (f : Fin n → HitLeg) (A : Finset (Fin n)),
    A.card = 16 ∧ (∀ i ∈ A, f i ∈ F) ∧ u = hitProduct f}).topologicalClosure

theorem hitOccupied_eq {d : ℕ} {e : Fin d → HitLeg} (he : Orthonormal ℂ e) (n : ℕ) :
    hitOccupied e n = occupiedProducts (Submodule.span ℂ (range e)) n := by
  let S : Set (HitTuple n) := {u | ∃ (f : Fin n → HitLeg) (A : Finset (Fin n)),
    A.card = 16 ∧ (∀ i ∈ A, f i ∈ Submodule.span ℂ (range e)) ∧ u = hitProduct f}
  have h₁ : (⨆ a : HitLabel n d, hitSummand e a) ≤ Submodule.span ℂ S := by
    refine iSup_le fun a => Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨A, hA⟩ := Finset.powersetCard_nonempty.mpr a.property
    obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hA
    refine Submodule.subset_span ⟨f, A, hCard, ?_, rfl⟩
    intro i hi
    have hsome := (Finset.mem_filter.mp (hSub hi)).2
    have hfi := hf i
    cases h : a.val i with
    | none => simp [h] at hsome
    | some j =>
      rw [h] at hfi
      exact Submodule.subset_span ⟨j, (show f i = e j from hfi).symm⟩
  have h₂ : Submodule.span ℂ S ≤ hitOccupied e n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, A, hA, hf, rfl⟩
    exact hitOccupied_product he f A hA hf
  exact le_antisymm (fun _ h => closure_mono h₁ h)
    (fun _ h => closure_minimal h₂ (Submodule.isClosed_topologicalClosure _) h)

theorem hitBand_iff (c : Constants) (V : Set Space3) (m : ℕ) {d : ℕ}
    {e : Fin d → HitLeg} (he : Orthonormal ℂ e) (v : (bandSpace c V).E) :
    v ∈ hitBand c V m e ↔
      let u := bandInclusion c V v
      finiteCount (base c) m u ∧ ∀ n ≤ m,
        hitCoord (base c) n u ∈ occupiedProducts (Submodule.span ℂ (range e)) n := by
  simp_rw [← hitOccupied_eq he]
  rfl

/-- The finite input accuracies may tighten the exponential bound.
Both the mode dimension and the band count may vary below their caps. -/
def Captures (c : Constants) {V : Set Space3} (hV : MeasurableSet V)
    (P : Op completedHilbert) (K : Set HitLeg) (dim : ℕ) (b ε : ℝ) : Prop :=
  ∀ d ≤ dim, ∀ (e : Fin d → HitLeg), Orthonormal ℂ e → (∀ j, e j ∈ K) →
    ∀ m ≤ ⌊b^5⌋₊, ‖(1 - P) * hitProjection c hV m e‖ ≤ min (Real.exp (-b)) ε

theorem nearbyLift_captures (c : Constants) (g : Bump) {K : Set HitLeg} (hK : IsCompact K)
    (dim : ℕ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ {V : Set Space3} (hV : MeasurableSet V),
      Captures c hV (nearbyLift c hV g D) K dim b ε := by
  let δ := min (Real.exp (-b)) ε
  have hδ : 0 < δ := lt_min (Real.exp_pos _) hε
  have h : ∀ᶠ D : ℝ in atTop, ∀ d ≤ dim, ∀ m ≤ ⌊b^5⌋₊,
      ∀ {V : Set Space3} (hV : MeasurableSet V) (e : Fin d → HitLeg), Orthonormal ℂ e →
        (∀ j, e j ∈ K) → ‖(1 - nearbyLift c hV g D) * hitProjection c hV m e‖ ≤ δ :=
    (eventually_all_finite (finite_Iic dim)).mpr fun d _ =>
      (eventually_all_finite (finite_Iic ⌊b^5⌋₊)).mpr fun m _ => nearbyLift_hit c g m d hK hδ
  filter_upwards [h] with D hD V hV d hd e ho hMem m hm
  exact hD d hd m hm hV e ho hMem

end QG.Scalar.Integration.RegisteredNearby
