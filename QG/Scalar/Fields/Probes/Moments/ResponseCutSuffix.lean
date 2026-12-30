import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion
import QG.Scalar.Fields.Probes.Moments.ResponseSlopeDomains
import QG.Scalar.Fields.Probes.Moments.ResponseAssignedWait

/-! Order-one cut transport for probes and signed insertions in the exact word. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private responseActualMarkLetters responseInverseLetter responseKickAmplitude
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private responseHistoryLetters_mem from QG.Scalar.Fields.Probes.Moments.ResponseSlopeDomains
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion
open private responseExperimentLetters_valid from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

variable {c : Constants} {x : Realized c}

/-- The cut pullback of the actual fixed probe preserves the full shifted
    energy power at each positive integer order. -/
theorem response_literal_probe_cut_price (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (z : Label) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 0 < m) :
    ∃ C ≥ (1 : ℝ), ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power m) (x.J.symm u) y →
      (S.fock c.hbar).energy.graphBound m
        (x.J.symm (w.W (responseProbe L (amplitude c.hbar z)) u)) (C * ‖y‖) := by
  let E := (S.fock c.hbar).energy
  let f := responseProbe L (amplitude c.hbar z)
  have hE := S.energyScale c.quantum
  have hw (n : ℕ) := response_scaled_label_weight (c := c) z hL L⁻¹ n
  have hf : Amplitude f := (hw 0).1
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, D, hD, hSymbol⟩ :=
    a.realizes_symbol S hs (Removal.graphInverse E) (Removal.graphInverse_self hE.nonnegative)
      hWaves m
  let M := C * normAmp (weightAmp (labelWeight (m+1)) f) +
    D * normAmp (weightAmp (labelWeight 0) f)
  have hM : 0 ≤ M := add_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _))
    (mul_nonneg hD.le (Real.sqrt_nonneg _))
  have hStone := (generators_spec a S B hf).1
  obtain ⟨T, _, Q, _, _, hQ, hT, _, hComm⟩ :=
    Removal.extend_realization c.quantum hE.nonnegative (hE.core zero_le_one)
      (hSymbol f hf (hw (m+1)).2.1 (hw 0).2.1) (cut_graph a S B hf hStone)
  refine ⟨Real.exp M, Real.one_le_exp hM, ?_⟩
  intro u y hy
  obtain ⟨p, hp, hpn⟩ := Removal.propagate_inverse hE.nonnegative hStone
    (cut_line a S B hf) m hm T Q hT hComm 1 y
  have hU : x.J.symm (w.W f u) = a.W S B f (x.J.symm u) := by
    have h := congrArg x.J.symm (field_action x a S B hx w hf (x.J.symm u))
    simpa only [x.J.apply_symm_apply, x.J.symm_apply_apply] using h
  rw [one_smul, ← (Removal.graphInverse_iff hE.nonnegative m _ _).mp hy, ← hU] at hp
  refine ⟨p, (Removal.graphInverse_iff hE.nonnegative m _ _).mpr hp, hpn.trans ?_⟩
  rw [abs_one, mul_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hQ) (norm_nonneg _)

private theorem response_labLetter_cases (w : Field x) (L : ℝ) (s : TestsAtMarks)
    (i : ResponseLetter x) (hi : i ∈ s.flatMap (responseActualMarkLetters w L)) :
    (∃ t : ℝ, i = .inl (x.wait t)) ∨
      (∃ z : Label, i = .inl (w.W (responseProbe L (amplitude c.hbar z)))) ∨
      (∃ (z : Label) (sign : Bool), i = .inr (if sign then L • dilate L (amplitude c.hbar z)
        else -(L • dilate L (amplitude c.hbar z)))) := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hi
  simp only [responseActualMarkLetters, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_cons] at ha
  rcases ha with ⟨j, hj, rfl⟩ | rfl | hj
  · rcases responseHistoryLetters_mem L a.1 j hj with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
    · exact Or.inl ⟨-(L * v.2), congrArg Sum.inl (LinearIsometryEquiv.ext (physicalWait_symm _))⟩
    · exact Or.inr (Or.inr ⟨v.1, false, rfl⟩)
  · exact Or.inr (Or.inl ⟨a.2, rfl⟩)
  · rcases responseHistoryLetters_mem L a.1 i hj with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
    · exact Or.inl ⟨L * v.2, rfl⟩
    · exact Or.inr (Or.inr ⟨v.1, true, rfl⟩)

private theorem response_list_uniform {α : Type*} (l : List α) (P : α → ℝ → Prop) (b : ℝ)
    (hm : ∀ i, Monotone (P i)) (h : ∀ i ∈ l, ∃ C ≥ b, P i C) :
    ∃ C ≥ b, ∀ i ∈ l, P i C := by
  induction l with
  | nil => exact ⟨b, le_rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨C, hC, hHead⟩ := h i List.mem_cons_self
    obtain ⟨D, _, hTail⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hm _ (le_max_left _ _) hHead
    · exact hm _ (le_max_right _ _) (hTail _ hj)

private theorem response_labLiteralStones (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (s : TestsAtMarks)
    {L : ℝ} (hL : 0 < L) :
    ∃ C ≥ (0 : ℝ), ∀ f, Sum.inr f ∈ s.flatMap (responseActualMarkLetters w L) →
      ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      ∃ d, Graph (w.Φ f).operator u d ∧ ‖d‖ ≤ C * ‖y‖ := by
  let P (i : ResponseLetter x) (C : ℝ) : Prop :=
    match i with
    | .inl _ => True
    | .inr f => ∀ u y : x.H.E, Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      ∃ d, Graph (w.Φ f).operator u d ∧ ‖d‖ ≤ C * ‖y‖
  have hm (i : ResponseLetter x) : Monotone (P i) := by
    intro C D hCD hC
    cases i with
    | inl _ => trivial
    | inr f =>
      intro u y hy
      obtain ⟨d, hd, hdn⟩ := hC u y hy
      exact ⟨d, hd, hdn.trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩
  obtain ⟨C, hC, hBound⟩ := response_list_uniform _ P 0 hm (fun i hi => by
    cases i with
    | inl _ => exact ⟨0, le_rfl, trivial⟩
    | inr f =>
      rcases response_labLetter_cases w L s _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨z, sign, h⟩
      · cases h
      · cases h
      · cases h
        obtain ⟨D, hD, hPrice⟩ := response_literal_signed_stone_price w a S B hx z hL
        exact ⟨D, hD, hPrice sign⟩)
  exact ⟨C, hC, fun f hf => hBound (.inr f) hf⟩

/-- Uniform first cut-energy control of the actual reached columns is
    sufficient for the finite incident band estimate. The scale is fixed
    before the common constant is chosen. -/
def ResponseFiniteBandCutSuffixPrice (w : Field x) (s : TestsAtMarks)
    (S : Sectors x.H) (L C : ℝ) : Prop :=
  ∀ (front rear : List (ResponseLetter x)) (f : Amp),
    responseExperimentLetters w L s = front ++ Sum.inr f :: rear →
    ∀ (n : ℕ) (v y : x.H.E), x.F.energy.P (band freq n) v = v →
    Graph (x.F.energy.power (23 / 15)) v y →
    (S.fock c.hbar).energy.graphBound 1
      (x.J.symm (responseWordUnitary w 0 rear v)) (C * ‖y‖)

/-- Literal Schwartz kicks turn a cut suffix estimate into the maximal
    physical insertion estimate on the exact signed word. -/
theorem response_finiteBandStone_of_cutSuffix (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hSuffix : ResponseFiniteBandCutSuffixPrice w s S L C) :
    ∃ D ≥ (0 : ℝ), ResponseFiniteBandStoneBounds w s L D := by
  obtain ⟨D, hD, hStone⟩ := response_labLiteralStones w a S B hx s hL
  refine ⟨D*C, mul_nonneg hD hC, fun front rear f he n v y hv hy => ?_⟩
  obtain ⟨front', rear', hLab, _⟩ := response_labSuffix w L s he
  have hf : Sum.inr f ∈ s.flatMap (responseActualMarkLetters w L) := by
    rw [hLab]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨z, hz, hzn⟩ := hSuffix front rear f he n v y hv hy
  obtain ⟨d, hd, hdn⟩ := hStone f hf _ z hz
  refine ⟨d, hd, ?_⟩
  rw [mul_assoc]
  exact hdn.trans (mul_le_mul_of_nonneg_left hzn hD)

private theorem response_cutWord_orderOne (w : Field x) (E : Spectrum x.H)
    (letters : List (ResponseLetter x)) {C : ℝ} (hC : 1 ≤ C)
    (hValid : ∀ f, Sum.inr f ∈ letters → Amplitude f)
    (hConst : ∀ U, Sum.inl U ∈ letters → ∀ u y : x.H.E,
      Graph (E.power 1) (x.J.symm u) y → E.graphBound 1 (x.J.symm (U u)) (C * ‖y‖))
    {u y : x.H.E} (hy : Graph (E.power 1) (x.J.symm u) y) :
    E.graphBound 1 (x.J.symm (responseWordUnitary w 0 letters u)) (C^letters.length * ‖y‖) := by
  induction letters with
  | nil => exact ⟨y, hy, by rw [List.length_nil, pow_zero, one_mul]⟩
  | cons l rear ih =>
    obtain ⟨z, hz, hzn⟩ := ih
      (fun f hf => hValid f (List.mem_cons_of_mem _ hf))
      (fun U hU => hConst U (List.mem_cons_of_mem _ hU))
    have hC₀ := zero_le_one.trans hC
    have hStep : E.graphBound 1
        (x.J.symm (responseLetterUnitary w 0 l (responseWordUnitary w 0 rear u))) (C * ‖z‖) := by
      cases l with
      | inl U => exact hConst U List.mem_cons_self _ _ hz
      | inr f =>
        change E.graphBound 1 (x.J.symm (w.W ((0 : ℝ) • f)
          (responseWordUnitary w 0 rear u))) (C * ‖z‖)
        rw [fieldLine_zero w (hValid f List.mem_cons_self)]
        exact ⟨z, hz, le_mul_of_one_le_left (norm_nonneg _) hC⟩
    obtain ⟨v, hv, hvn⟩ := hStep
    refine ⟨v, hv, hvn.trans ?_⟩
    rw [List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hzn hC₀

/-- The exact zero-strength laboratory suffix needs only the initial
    cut comparison and the graph estimates for the signed waits.
    Marked probes preserve the cut order directly and all other kicks
    in the suffix evaluate to the identity. -/
theorem response_laboratoryStone_of_cutWaits (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L p K : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (hInitial : ∀ u y : x.H.E, Graph (x.F.energy.power p) u y →
      (S.fock c.hbar).energy.graphBound 1 (x.J.symm u) (K * ‖y‖))
    (hWait : ∀ t : ℝ, Sum.inl (x.wait t) ∈ s.flatMap (responseActualMarkLetters w L) →
      ∃ A ≥ (1 : ℝ), ∀ u y : x.H.E,
        Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
        (S.fock c.hbar).energy.graphBound 1 (x.J.symm (x.wait t u)) (A * ‖y‖)) :
    ∃ D ≥ (0 : ℝ), ResponseLaboratoryStonePrice w s L p D := by
  let E := (S.fock c.hbar).energy
  let letters := s.flatMap (responseActualMarkLetters w L)
  let P (i : ResponseLetter x) (C : ℝ) : Prop :=
    match i with
    | .inl U => ∀ u y : x.H.E, Graph (E.power 1) (x.J.symm u) y →
      E.graphBound 1 (x.J.symm (U u)) (C * ‖y‖)
    | .inr _ => True
  have hm (i : ResponseLetter x) : Monotone (P i) := by
    intro C D hCD hC
    cases i with
    | inr _ => trivial
    | inl U =>
      intro u y hy
      obtain ⟨z, hz, hzn⟩ := hC u y hy
      exact ⟨z, hz, hzn.trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩
  have hLetter (i : ResponseLetter x) (hi : i ∈ letters) : ∃ C ≥ (1 : ℝ), P i C := by
    rcases response_labLetter_cases w L s i hi with ⟨t, hEq⟩ | ⟨z, hEq⟩ | ⟨z, sign, hEq⟩
    · rw [hEq] at hi ⊢
      obtain ⟨M, hM, hPrice⟩ := hWait t hi
      exact ⟨M, hM, hPrice⟩
    · rw [hEq]
      obtain ⟨M, hM, hPrice⟩ := response_literal_probe_cut_price w a S B hx z hL Nat.one_pos
      refine ⟨M, hM, ?_⟩
      simpa only [P, E, Nat.cast_one] using hPrice
    · rw [hEq]
      exact ⟨1, le_rfl, trivial⟩
  obtain ⟨C, hC, hConst⟩ := response_list_uniform letters P 1 hm hLetter
  obtain ⟨D, hD, hStones⟩ := response_labLiteralStones w a S B hx s hL
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨D * (C^letters.length * K), by positivity, ?_⟩
  intro front rear f he u y hy
  change letters = front ++ Sum.inr f :: rear at he
  have hRear (i : ResponseLetter x) (hi : i ∈ rear) : i ∈ letters := by
    rw [he]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)
  have hf : Sum.inr f ∈ letters := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have hValid (f' : Amp) (hf' : Sum.inr f' ∈ rear) : Amplitude f' :=
    responseExperimentLetters_valid w hL s (.inr f')
      (List.mem_cons_of_mem _ (List.mem_append_left _ (hRear _ hf')))
  obtain ⟨y₀, hy₀, hy₀n⟩ := hInitial u y hy
  obtain ⟨z, hz, hzn⟩ := response_cutWord_orderOne w E rear hC hValid
    (fun U hU => hConst (.inl U) (hRear _ hU)) hy₀
  obtain ⟨d, hd, hdn⟩ := hStones f hf _ z hz
  have hLen : rear.length ≤ letters.length := by rw [he, List.length_append, List.length_cons]; omega
  have hBound : ‖z‖ ≤ C^letters.length * K * ‖y‖ := by
    rw [mul_assoc]
    exact hzn.trans (mul_le_mul (pow_le_pow_right₀ hC hLen) hy₀n (norm_nonneg _) (by positivity))
  refine ⟨d, hd, ?_⟩
  rw [mul_assoc]
  exact hdn.trans (mul_le_mul_of_nonneg_left hBound hD)

/-- A cut suffix price uniform over all finite bands closes the physical
    slope at zero, with the original experiment and scale. -/
theorem responseSlope_of_cutSuffix (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hSuffix : ResponseFiniteBandCutSuffixPrice w s S L C) :
    SlopeAt w s L (fun v => deriv (fun b => quantumResponse w s L b v) 0) := by
  obtain ⟨D, hD, hStone⟩ := response_finiteBandStone_of_cutSuffix w s a S B hx hL hC hSuffix
  exact (responseSlope_of_finiteBandInsertions w s hL hD hStone).1

end QG.Scalar.Fields
