import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
import QG.Scalar.Fields.Reconstruction.SourceFlight

/-! A fixed list of response letters parametrized by the physical length. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson
open private responseActualMarkLetters responseInverseLetter responseKickAmplitude
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- A family of literal waits, probes, or signed generators. -/
def ResponsePlannedLetter (w : Field x) (f : ℝ → ResponseLetter x) : Prop :=
  (∃ T : ℝ, ∀ L, f L = Sum.inl (x.wait (L*T))) ∨
  (∃ z : Label, ∀ L, f L = Sum.inl (w.W (responseProbe L (amplitude c.hbar z)))) ∨
  (∃ (z : Label) (t : ℝ → ℝ), (∀ L ≥ (1 : ℝ), |t L| = L) ∧
    ∀ L, f L = Sum.inr (t L • dilate L (amplitude c.hbar z)))

private def responseHistoryPlan (d : History) : List (ℝ ⊕ Label) :=
  d.foldl (fun letters a => Sum.inl a.2 :: Sum.inr a.1 :: letters) []

private def responseHistoryPlanLetter (x : Realized c) : (ℝ ⊕ Label) → ℝ → ResponseLetter x
  | .inl T, L => .inl (x.wait (L*T))
  | .inr z, L => .inr (responseKickAmplitude c L z)

private theorem responseHistoryPlan_map (x : Realized c) (L : ℝ) (d : History) :
    (responseHistoryPlan d).map (fun u => responseHistoryPlanLetter x u L) =
      responseHistoryLetters x L d := by
  unfold responseHistoryPlan responseHistoryLetters
  exact (List.foldl_hom (List.map (fun u => responseHistoryPlanLetter x u L))
    (init := []) (fun _ _ => rfl)).symm

/-- Evaluating the fixed list at a length reproduces the marked response word,
including the reversed inverse history at each mark. -/
theorem response_letter_plan (w : Field x) (s : TestsAtMarks) :
    ∃ l : List (ℝ → ResponseLetter x),
      (∀ L, l.map (fun f => f L) = s.flatMap (responseActualMarkLetters w L)) ∧
        ∀ f ∈ l, ResponsePlannedLetter w f := by
  let mark (a : History × Label) : List (ℝ → ResponseLetter x) :=
    (responseHistoryPlan a.1).reverse.map (fun u L => responseInverseLetter (responseHistoryPlanLetter x u L)) ++
      (fun L => Sum.inl (w.W (responseProbe L (amplitude c.hbar a.2)))) ::
        (responseHistoryPlan a.1).map (responseHistoryPlanLetter x)
  have hMark (a : History × Label) (L : ℝ) :
      (mark a).map (fun f => f L) = responseActualMarkLetters w L a := by
    rw [responseActualMarkLetters, ← responseHistoryPlan_map x L a.1]
    simp only [mark, List.map_append, List.map_cons, List.map_map, List.map_reverse, Function.comp_def]
  refine ⟨s.flatMap mark, fun L => ?_, ?_⟩
  · simp only [List.map_flatMap, hMark]
  · intro f hf
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hf
    simp only [mark, List.mem_append, List.mem_map, List.mem_cons] at ha
    rcases ha with ⟨u, _, rfl⟩ | rfl | ⟨u, _, rfl⟩
    · cases u with
      | inl T =>
        refine Or.inl ⟨-T, fun L => ?_⟩
        change Sum.inl (x.wait (L*T)).symm = Sum.inl (x.wait (L*(-T)))
        rw [mul_neg]
        exact congrArg Sum.inl (LinearIsometryEquiv.ext (physicalWait_symm (L*T)))
      | inr z =>
        refine Or.inr (Or.inr ⟨z, fun L => -L, fun L hL => ?_, fun L => ?_⟩)
        · exact (abs_neg L).trans (abs_of_nonneg (zero_le_one.trans hL))
        · simp only [responseHistoryPlanLetter, responseInverseLetter, responseKickAmplitude, neg_smul]
    · exact Or.inr (Or.inl ⟨a.2, fun _ => rfl⟩)
    · cases u with
      | inl T => exact Or.inl ⟨T, fun _ => rfl⟩
      | inr z =>
        exact Or.inr (Or.inr ⟨z, id, fun L hL => abs_of_nonneg (zero_le_one.trans hL), fun _ => rfl⟩)

end QG.Scalar.Fields
