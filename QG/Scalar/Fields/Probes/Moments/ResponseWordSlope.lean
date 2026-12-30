import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord
import QG.Scalar.Fields.Returns.Closing.RareReturnWord

/-! The fixed-dilation derivative of the actual product of signed waits and
Stone impulses is determined by one insertion on each unperturbed suffix. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private movingUnitaryLimit fieldLine_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnWord

variable {c : Constants} {x : Realized c}

private theorem response_movingUnitary_hasDerivAt {H : Hilbert} (U : ℝ → Unitary H H)
    {f : ℝ → H.E} {v' d : H.E}
    (hU : ∀ z, ContinuousAt (fun t => U t z) 0)
    (hf : HasDerivAt f v' 0) (hd : HasDerivAt (fun t => U t (f 0)) d 0) :
    HasDerivAt (fun t => U t (f t)) (d + U 0 v') 0 := by
  simp only [hasDerivAt_iff_tendsto_slope_zero, zero_add] at hf hd ⊢
  have h := movingUnitaryLimit (V := U 0) hf
    ((hU v').tendsto.mono_left nhdsWithin_le_nhds)
  refine (hd.add h).congr ?_
  intro t
  rw [map_real_smul (U t) (U t).continuous, map_sub, ← smul_add, add_comm,
    sub_add_sub_cancel]

/-- Constant unitary factors retain the exact signed waits and marks.
An amplitude factor denotes the physical Stone line at that amplitude. -/
abbrev ResponseLetter (x : Realized c) := Unitary x.H x.H ⊕ Amp

def responseLetterUnitary (w : Field x) (b : ℝ) : ResponseLetter x → Unitary x.H x.H
  | .inl U => U
  | .inr f => w.W (b • f)

def responseLetterValid : ResponseLetter x → Prop
  | .inl _ => True
  | .inr f => Amplitude f

def responseWordUnitary (w : Field x) (b : ℝ) : List (ResponseLetter x) → Unitary x.H x.H
  | [] => LinearIsometryEquiv.refl ℂ x.H.E
  | a :: rest => (responseWordUnitary w b rest).trans (responseLetterUnitary w b a)

/-- One insertion tests the true incoming vector after the entire unperturbed
suffix of its kinetic and marked history has been applied. -/
def ResponseWordGraph (w : Field x) (v : x.H.E) : List (ResponseLetter x) → Prop
  | [] => True
  | a :: rest =>
    (match a with
      | .inl _ => True
      | .inr f => responseWordUnitary w 0 rest v ∈ (w.Φ f).operator.domain) ∧
      ResponseWordGraph w v rest

private theorem responseLetter_continuousAt (w : Field x) {a : ResponseLetter x}
    (ha : responseLetterValid a) (z : x.H.E) :
    ContinuousAt (fun t => responseLetterUnitary w t a z) 0 := by
  cases a with
  | inl U => exact continuousAt_const
  | inr f =>
    exact (fieldLine_continuous w ha z).continuousAt
/-- All physical Stone factors have a strong derivative at zero from the
one-insertion graphs. The continuous unitary paths allow the incident
vector of each factor to vary with strength. -/
theorem responseWord_differentiableAt (w : Field x) (v : x.H.E)
    (letters : List (ResponseLetter x))
    (hvalid : ∀ a ∈ letters, responseLetterValid a)
    (hgraph : ResponseWordGraph w v letters) :
    DifferentiableAt ℝ (fun b : ℝ => responseWordUnitary w b letters v) 0 := by
  induction letters with
  | nil => exact differentiableAt_const _
  | cons a rest ih =>
    have ha := hvalid a (List.mem_cons_self)
    have hCont := responseLetter_continuousAt w ha
    have hf := (ih (fun a ha => hvalid a (List.mem_cons_of_mem _ ha)) hgraph.2).hasDerivAt
    have hLine : DifferentiableAt ℝ
        (fun t : ℝ => responseLetterUnitary w t a (responseWordUnitary w 0 rest v)) 0 := by
      cases a with
      | inl U =>
        change DifferentiableAt ℝ (fun _ : ℝ => U (responseWordUnitary w 0 rest v)) 0
        exact differentiableAt_const _
      | inr f =>
        let u := responseWordUnitary w 0 rest v
        have hDom : u ∈ (w.Φ f).operator.domain := hgraph.1
        have hG : Graph (w.Φ f).operator u ((w.Φ f).operator ⟨u, hDom⟩) := ⟨hDom, rfl⟩
        exact (((w.physical f ha).2 _ _).mpr hG).differentiableAt
    exact (response_movingUnitary_hasDerivAt _ hCont hf hLine.hasDerivAt).differentiableAt

private theorem responseWordUnitary_append (w : Field x) (b : ℝ)
    (a d : List (ResponseLetter x)) (v : x.H.E) :
    responseWordUnitary w b (a ++ d) v =
      responseWordUnitary w b a (responseWordUnitary w b d v) := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, responseWordUnitary, LinearIsometryEquiv.trans_apply, ih]

private def responseKickAmplitude (c : Constants) (L : ℝ) (z : Label) : Amp :=
  L • dilate L (amplitude c.hbar z)

private theorem responseKickAmplitude_smul (c : Constants) (L b : ℝ) (z : Label) :
    responseKickAmplitude c L (b • z) = b • responseKickAmplitude c L z := by
  rw [responseKickAmplitude, amplitude_smul_label]
  have he (f : Amp) : dilate L (b • f) = b • dilate L f := by
    funext k i
    simp only [dilate, Pi.smul_apply, Complex.real_smul]
    ring
  rw [he, smul_comm L b]
  rfl

def responseHistoryLetters (x : Realized c) (L : ℝ) (d : History) : List (ResponseLetter x) :=
  d.foldl (fun letters a =>
    .inl (x.wait (L * a.2)) :: .inr (responseKickAmplitude c L a.1) :: letters) []

private theorem responseHistoryLetters_apply (w : Field x) (L b : ℝ) (d : History)
    (v : x.H.E) : responseWordUnitary w b (responseHistoryLetters x L d) v =
      run w L (scaled b d) v := by
  let prepr (letters : List (ResponseLetter x)) (a : Label × ℝ) :=
    Sum.inl (x.wait (L * a.2)) :: Sum.inr (responseKickAmplitude c L a.1) :: letters
  let op (U : Unitary x.H x.H) (a : Label × ℝ) :=
    (U.trans (w.W (responseKickAmplitude c L a.1))).trans (x.wait (L * a.2))
  suffices he : ∀ letters : List (ResponseLetter x),
      responseWordUnitary w b (d.foldl prepr letters) =
        (scaled b d).foldl op (responseWordUnitary w b letters) from
    congrArg (fun U : Unitary x.H x.H => U v) (he [])
  intro letters
  induction d generalizing letters with
  | nil => rfl
  | cons a d ih =>
    rw [List.foldl_cons, ih]
    simp only [scaled, List.map_cons, List.foldl_cons]
    congr 1
    ext y
    simp only [prepr, op, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      responseLetterUnitary, responseKickAmplitude_smul]

private theorem responseHistoryLetters_valid (x : Realized c) {L : ℝ} (hL : 0 < L)
    (d : History) : ∀ a ∈ responseHistoryLetters x L d, responseLetterValid a := by
  let prepr (letters : List (ResponseLetter x)) (a : Label × ℝ) :=
    Sum.inl (x.wait (L * a.2)) :: Sum.inr (responseKickAmplitude c L a.1) :: letters
  suffices he : ∀ letters : List (ResponseLetter x), (∀ a ∈ letters, responseLetterValid a) →
      ∀ a ∈ d.foldl prepr letters, responseLetterValid a from he [] (by simp)
  intro letters h
  induction d generalizing letters with
  | nil => exact h
  | cons u d ih =>
    rw [List.foldl_cons]
    apply ih
    intro a ha
    simp only [prepr, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · trivial
    · exact line_valid (dilate_valid hL (amplitude_valid c.quantum u.1)) L
    · exact h _ ha

private def responseInverseLetter : ResponseLetter x → ResponseLetter x
  | .inl U => .inl U.symm
  | .inr f => .inr (-f)

private theorem responseInverseLetter_valid {a : ResponseLetter x} (ha : responseLetterValid a) :
    responseLetterValid (responseInverseLetter a) := by
  cases a with
  | inl U => trivial
  | inr f => exact amplitude_neg ha

open private adjoint_unitaryOp from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

private theorem responseInverseLetter_apply (w : Field x) (b : ℝ)
    {a : ResponseLetter x} (ha : responseLetterValid a) (u : x.H.E) :
    responseLetterUnitary w b (responseInverseLetter a) u =
      (responseLetterUnitary w b a).symm u := by
  cases a with
  | inl U => rfl
  | inr f =>
    have he := field_unitaryOp_neg w (line_valid (show Amplitude f from ha) b)
    rw [adjoint_unitaryOp, ← smul_neg] at he
    exact congrArg (fun U : Op x.H => U u) he

private theorem responseInverseWord_apply (w : Field x) (b : ℝ)
    (d : List (ResponseLetter x)) (hd : ∀ a ∈ d, responseLetterValid a) (u : x.H.E) :
    responseWordUnitary w b (d.reverse.map responseInverseLetter) u =
      (responseWordUnitary w b d).symm u := by
  induction d generalizing u with
  | nil => rfl
  | cons a d ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      responseWordUnitary_append, responseWordUnitary, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_refl, id_eq, LinearIsometryEquiv.symm_trans]
    rw [responseInverseLetter_apply w b (hd a List.mem_cons_self)]
    exact ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)) _

private def responseActualMarkLetters (w : Field x) (L : ℝ) (a : History × Label) :
    List (ResponseLetter x) :=
  let d := responseHistoryLetters x L a.1
  d.reverse.map responseInverseLetter ++
    .inl (w.W (responseProbe L (amplitude c.hbar a.2))) :: d

/-- The exact experiment as a single ordered word. Dilation, signed waits,
probe unitaries and inverse histories are all retained as in quantumResponse. -/
def responseExperimentLetters (w : Field x) (L : ℝ) (s : TestsAtMarks) :
    List (ResponseLetter x) :=
  .inl (x.F.scaling L).symm :: (s.flatMap (responseActualMarkLetters w L) ++ [.inl (x.F.scaling L)])

private theorem responseHistoryLetters_length (L : ℝ) (d : History) :
    (responseHistoryLetters x L d).length = 2 * d.length := by
  let prepr (letters : List (ResponseLetter x)) (a : Label × ℝ) :=
    Sum.inl (x.wait (L * a.2)) :: Sum.inr (responseKickAmplitude c L a.1) :: letters
  suffices h : ∀ letters : List (ResponseLetter x),
      (d.foldl prepr letters).length = letters.length + 2 * d.length from
    (h []).trans (zero_add _)
  intro letters
  induction d generalizing letters with
  | nil => simp
  | cons a d ih =>
    simp only [List.foldl_cons, ih, prepr, List.length_cons]
    omega

/-- The number of unitary and Stone factors depends only on the chosen
marked list. It is uniform in the scale and strength. -/
theorem responseExperimentLetters_length (w : Field x) (L : ℝ) (s : TestsAtMarks) :
    (responseExperimentLetters w L s).length =
      (s.map fun a => 4 * a.1.length + 1).sum + 2 := by
  have hMark (a : History × Label) :
      (responseActualMarkLetters w L a).length = 4 * a.1.length + 1 := by
    simp only [responseActualMarkLetters, List.length_append, List.length_map, List.length_reverse,
      List.length_cons, responseHistoryLetters_length]
    omega
  simp only [responseExperimentLetters, List.length_cons, List.length_append, List.length_nil,
    List.length_flatMap, hMark]

private theorem responseActualMarkLetters_apply (w : Field x)
    {L : ℝ} (hL : 0 < L) (b : ℝ) (a : History × Label) (v : x.H.E) :
    responseWordUnitary w b (responseActualMarkLetters w L a) v =
      macroscopic w L (scaled b a.1) (amplitude c.hbar a.2) v := by
  have hRun : responseWordUnitary w b (responseHistoryLetters x L a.1) =
      run w L (scaled b a.1) := by
    ext u
    exact responseHistoryLetters_apply w L b a.1 u
  rw [responseActualMarkLetters, responseWordUnitary_append,
    responseInverseWord_apply w b _ (responseHistoryLetters_valid x hL a.1), responseWordUnitary,
    LinearIsometryEquiv.trans_apply, responseLetterUnitary, hRun]
  rfl

theorem responseExperimentLetters_apply (w : Field x)
    {L : ℝ} (hL : 0 < L) (b : ℝ) (s : TestsAtMarks) (v : x.H.E) :
    responseWordUnitary w b (responseExperimentLetters w L s) v = quantumResponse w s L b v := by
  have hWord (u : x.H.E) :
      responseWordUnitary w b (s.flatMap (responseActualMarkLetters w L)) u =
        ((s.map fun a => macroscopic w L (scaled b a.1) (amplitude c.hbar a.2)).prod) u := by
    induction s generalizing u with
    | nil => rfl
    | cons a s ih =>
      simp only [List.flatMap_cons, responseWordUnitary_append, responseActualMarkLetters_apply w hL,
        List.map_cons, List.prod_cons, ih]
      rfl
  simp only [responseExperimentLetters, responseWordUnitary,
    LinearIsometryEquiv.trans_apply, responseWordUnitary_append, responseLetterUnitary,
    LinearIsometryEquiv.coe_refl, id_eq, hWord]
  rfl

private theorem responseExperimentLetters_valid (w : Field x) {L : ℝ} (hL : 0 < L)
    (s : TestsAtMarks) : ∀ a ∈ responseExperimentLetters w L s, responseLetterValid a := by
  intro a ha
  simp only [responseExperimentLetters, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | ⟨t, _, ht⟩ | rfl
  · trivial
  · simp only [responseActualMarkLetters, List.mem_append, List.mem_map, List.mem_reverse,
      List.mem_cons] at ht
    rcases ht with ⟨u, hu, rfl⟩ | rfl | ht
    · exact responseInverseLetter_valid (responseHistoryLetters_valid x hL t.1 u hu)
    · trivial
    · exact responseHistoryLetters_valid x hL t.1 a ht
  · trivial

/-- A graph for the actual single insertions on every incident vector of
order 23/15 gives the genuine fixed-dilation slope. -/
theorem responseSlope_of_wordGraphs (w : Field x) {L : ℝ} (hL : 0 < L) (s : TestsAtMarks)
    (hGraph : ∀ v ∈ (x.F.energy.power (23 / 15)).domain,
      ResponseWordGraph w v (responseExperimentLetters w L s)) :
    SlopeAt w s L (fun v => deriv (fun b => quantumResponse w s L b v) 0) := by
  intro v hv
  exact (by
    simpa only [responseExperimentLetters_apply w hL] using
      responseWord_differentiableAt w v (responseExperimentLetters w L s)
        (responseExperimentLetters_valid w hL s) (hGraph v hv) :
    DifferentiableAt ℝ (fun b => quantumResponse w s L b v) 0).hasDerivAt

/-- A common bound on the norm of each physical Stone column, evaluated
on the same suffixes as the strong-derivative graph condition. -/
def ResponseWordInsertionBound (w : Field x) (v : x.H.E) (C : ℝ) :
    List (ResponseLetter x) → Prop
  | [] => True
  | a :: rest =>
    (match a with
      | .inl _ => True
      | .inr f => ∃ z, Graph (w.Φ f).operator (responseWordUnitary w 0 rest v) z ∧ ‖z‖ ≤ C) ∧
      ResponseWordInsertionBound w v C rest

/-- The strong derivative costs at most one column bound per letter.
Constant unitaries transport the derivative without changing its norm. -/
theorem responseWord_hasDerivAt_le (w : Field x) (v : x.H.E)
    (letters : List (ResponseLetter x)) {C : ℝ} (hC : 0 ≤ C)
    (hvalid : ∀ a ∈ letters, responseLetterValid a)
    (hbudget : ResponseWordInsertionBound w v C letters) :
    ∃ y, HasDerivAt (fun b : ℝ => responseWordUnitary w b letters v) y 0 ∧
      ‖y‖ ≤ (letters.length : ℝ) * C := by
  induction letters with
  | nil => exact ⟨0, hasDerivAt_const (0 : ℝ) v, by simp⟩
  | cons a rest ih =>
    obtain ⟨v', hv', hvNorm⟩ := ih
      (fun a ha => hvalid a (List.mem_cons_of_mem _ ha)) hbudget.2
    have ha := hvalid a List.mem_cons_self
    have hd : ∃ d, HasDerivAt
        (fun b : ℝ => responseLetterUnitary w b a (responseWordUnitary w 0 rest v)) d 0 ∧
        ‖d‖ ≤ C := by
      cases a with
      | inl U =>
        exact ⟨0, hasDerivAt_const (0 : ℝ) (U (responseWordUnitary w 0 rest v)),
          by simpa using hC⟩
      | inr f =>
        obtain ⟨z, hz, hzNorm⟩ := hbudget.1
        exact ⟨Complex.I • z, ((w.physical f ha).2 _ _).mpr hz,
          by simpa only [norm_smul, Complex.norm_I, one_mul] using hzNorm⟩
    obtain ⟨d, hd, hdNorm⟩ := hd
    refine ⟨d + responseLetterUnitary w 0 a v',
      response_movingUnitary_hasDerivAt _ (responseLetter_continuousAt w ha) hv' hd, ?_⟩
    calc
      _ ≤ ‖d‖ + ‖responseLetterUnitary w 0 a v'‖ := norm_add_le _ _
      _ ≤ C + (rest.length : ℝ) * C := by
        rw [(responseLetterUnitary w 0 a).norm_map]
        exact add_le_add hdNorm hvNorm
      _ = _ := by rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- The bound on the physical same-dilation slope obtained by pricing
every Stone insertion in the actual signed experiment. -/
theorem responseSlope_norm_le_of_wordInsertions (w : Field x) {L : ℝ} (hL : 0 < L)
    (s : TestsAtMarks) (v : x.H.E) {C : ℝ} (hC : 0 ≤ C)
    (hbudget : ResponseWordInsertionBound w v C (responseExperimentLetters w L s)) :
    ‖deriv (fun b => quantumResponse w s L b v) 0‖ ≤
      ((responseExperimentLetters w L s).length : ℝ) * C := by
  obtain ⟨y, hy, hn⟩ := responseWord_hasDerivAt_le w v (responseExperimentLetters w L s) hC
    (responseExperimentLetters_valid w hL s) hbudget
  simp only [responseExperimentLetters_apply w hL] at hy
  rwa [hy.deriv]

end QG.Scalar.Fields
