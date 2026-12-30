import QG.Scalar.Fields.Probes.Moments.ResponseStoneEndpoint
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Apply laboratory one-insertion bounds to the exact comoving experiment.
Both dilations are kept outside the laboratory marked word. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseWordUnitary_append from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

variable {c : Constants} {x : Realized c}

private theorem response_labSuffix (w : Field x) (L : ℝ) (s : TestsAtMarks)
    {front rear : List (ResponseLetter x)} {f : Amp}
    (he : responseExperimentLetters w L s = front ++ Sum.inr f :: rear) :
    ∃ front' rear' : List (ResponseLetter x),
      s.flatMap (responseActualMarkLetters w L) = front' ++ Sum.inr f :: rear' ∧
      rear = rear' ++ [Sum.inl (x.F.scaling L)] := by
  cases front with
  | nil => simp [responseExperimentLetters] at he
  | cons a front' =>
    have he' := (List.cons.inj he).2
    change s.flatMap (responseActualMarkLetters w L) ++ [Sum.inl (x.F.scaling L)] =
      front' ++ Sum.inr f :: rear at he'
    have hLast : (front' ++ Sum.inr f :: rear).getLast? = some (Sum.inl (x.F.scaling L)) := by
      rw [← he']
      simp
    have hRear : rear.getLast? = some (Sum.inl (x.F.scaling L)) := by
      cases rear with
      | nil => simp at hLast
      | cons b rear => simpa using hLast
    have hTail := (List.dropLast_append_getLast? (l := rear)
      (a := Sum.inl (x.F.scaling L)) (by rw [hRear]; simp)).symm
    refine ⟨front', rear.dropLast, ?_, hTail⟩
    rw [hTail, ← List.cons_append, ← List.append_assoc] at he'
    exact List.append_cancel_right he'

/-- The one-insertion laboratory estimate is on the exact suffix of the
    physical word, with no comoving dilation included in the price. -/
def ResponseLaboratoryStonePrice (w : Field x) (s : TestsAtMarks) (L p C : ℝ) : Prop :=
  ∀ (front rear : List (ResponseLetter x)) (f : Amp),
    s.flatMap (responseActualMarkLetters w L) = front ++ Sum.inr f :: rear →
      ∀ u y : x.H.E, Graph (x.F.energy.power p) u y →
        ∃ d, Graph (w.Φ f).operator (responseWordUnitary w 0 rear u) d ∧ ‖d‖ ≤ C * ‖y‖

/-- The laboratory order `23/15` price of the published one-insertion
    word gives a finite-band Stone bound, with the same constant at each
    fixed scale `L ≥ 1` after incident dilation. -/
theorem response_finiteBandStone_of_lab (w : Field x) (s : TestsAtMarks)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hLab : ResponseLaboratoryStonePrice w s L (23 / 15) C) :
    ResponseFiniteBandStoneBounds w s L C := by
  intro front rear f he _ v z _ hz
  obtain ⟨front', rear', hWord, hRear⟩ := response_labSuffix w L s he
  have hScale : x.F.energy.graphBound (23 / 15) (x.F.scaling L v) ‖z‖ := by
    rw [hF] at hz ⊢
    change (S.fock c.hbar).energy.graphBound (23 / 15) (S.scaling L v) ‖z‖
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using
      sharpReturn_scaling_power c S (zero_lt_one.trans_le hL) (by norm_num : 0 ≤ (23 / 15 : ℝ)) hz
  obtain ⟨y, hy, hyn⟩ := hScale
  obtain ⟨d, hd, hdn⟩ := hLab front' rear' f hWord _ _ hy
  rw [hRear, responseWordUnitary_append]
  exact ⟨d, hd, hdn.trans (mul_le_mul_of_nonneg_left hyn hC)⟩

end QG.Scalar.Fields
