import QG.Scalar.Dynamics.Einstein.MarkedWords.LetterPlan
import QG.Scalar.Dynamics.Einstein.MarkedWords.MixedPair

/-! Uniform pair prices from the fixed plans of the literal response words. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private ResponseCutMixedBound.mono from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem plannedPairs_preserves (w : Field x) {ι : Type}
    (L : ι → ℝ) (hL : ∀ i, 1 ≤ L i) (R : (ι → x.H.E) → Prop)
    (hPres : ∀ u, R u →
      (∀ T : ℝ, R (fun i => x.wait (L i*T) (u i))) ∧
      ∀ z : Label, R (fun i => w.W (responseProbe (L i) (amplitude c.hbar z)) (u i)))
    (l : List (ℝ → ResponseLetter x)) (hl : ∀ f ∈ l, ResponsePlannedLetter w f)
    (u : ι → x.H.E) (hu : R u) :
    R (fun i => responseWordUnitary w 0 (l.map (fun f => f (L i))) (u i)) := by
  induction l with
  | nil => exact hu
  | cons f l ih =>
    have hTail := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    rcases hl f List.mem_cons_self with ⟨T, hT⟩ | ⟨z, hz⟩ | ⟨z, t, _, ht⟩
    · simpa only [List.map_cons, responseWordUnitary, LinearIsometryEquiv.trans_apply, hT,
        responseLetterUnitary] using (hPres _ hTail).1 T
    · simpa only [List.map_cons, responseWordUnitary, LinearIsometryEquiv.trans_apply, hz,
        responseLetterUnitary] using (hPres _ hTail).2 z
    · have hZero (i : ι) (y : x.H.E) :
          responseLetterUnitary w 0 (f (L i)) y = y := by
        rw [ht, responseLetterUnitary]
        exact fieldLine_zero w
          (line_valid (dilate_valid (zero_lt_one.trans_le (hL i)) (amplitude_valid c.quantum z))
            (t (L i))) y
      simpa only [List.map_cons, responseWordUnitary, LinearIsometryEquiv.trans_apply, hZero]
        using hTail

private theorem plannedPairs_split (l : List (ℝ → ResponseLetter x)) (L : ℝ)
    (front rear : List (ResponseLetter x)) (g : Amp)
    (h : l.map (fun f => f L) = front ++ Sum.inr g :: rear) :
    ∃ (pre suf : List (ℝ → ResponseLetter x)) (f : ℝ → ResponseLetter x),
      l = pre ++ f :: suf ∧ pre.map (fun f => f L) = front ∧
        f L = Sum.inr g ∧ suf.map (fun f => f L) = rear := by
  obtain ⟨pre, tail, hWhole, hPre, hTail⟩ := List.map_eq_append_iff.mp h
  obtain ⟨f, suf, rfl, hf, hSuf⟩ := List.map_eq_cons_iff.mp hTail
  exact ⟨pre, suf, f, hWhole, hPre, hf, hSuf⟩

/-- Preserving the incident and once-differentiated families under the
zero-strength word gives one pair-price constant for all lengths. -/
theorem response_planned_pairs (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar) (s : TestsAtMarks)
    {ι : Type} (L P : ι → ℝ) (hL : ∀ i, 1 ≤ L i) (hP : ∀ i, 0 ≤ P i)
    (A D : (ι → x.H.E) → Prop)
    (hPres : ∀ R ∈ [A,D], ∀ u, R u →
      (∀ T : ℝ, R (fun i => x.wait (L i*T) (u i))) ∧
      ∀ z : Label, R (fun i => w.W (responseProbe (L i) (amplitude c.hbar z)) (u i)))
    (hGen : ∀ u, A u → ∀ (z : Label) (t : ℝ → ℝ), (∀ L ≥ (1 : ℝ), |t L| = L) →
      ∃ d, D d ∧ ∀ i, Graph (w.Φ (t (L i) • dilate (L i) (amplitude c.hbar z))).operator
        (u i) (d i))
    (hMix : ∀ u, D u → ∃ C ≥ (1 : ℝ), ∀ i, ResponseCutMixedBound x S (u i) (C*P i))
    (v : ι → x.H.E) (hv : A v) :
    ∃ C ≥ (1 : ℝ), ∀ i, ResponsePairPrice w (v i) (C * (L i)^(23/15 : ℝ) * P i)
      (s.flatMap (responseActualMarkLetters w (L i))) := by
  obtain ⟨l, hEval, hLetter⟩ := response_letter_plan w s
  let run (part : List (ℝ → ResponseLetter x)) (u : ι → x.H.E) (i : ι) : x.H.E :=
    responseWordUnitary w 0 (part.map (fun f => f (L i))) (u i)
  have hRun (R : (ι → x.H.E) → Prop) (hR : R ∈ [A,D])
      (part : List (ℝ → ResponseLetter x)) (hPart : part.Sublist l)
      (u : ι → x.H.E) (hu : R u) : R (run part u) :=
    plannedPairs_preserves w L hL R (hPres R hR) part
      (fun f hf => hLetter f (hPart.subset hf)) u hu
  let segments := l.inits.flatMap List.tails
  let Mixed (d : ι → x.H.E) (part : List (ℝ → ResponseLetter x)) (C : ℝ) : Prop :=
    ∀ i, ResponseCutMixedBound x S (run part d i) (C * P i)
  have hMixedMono (d : ι → x.H.E) (part : List (ℝ → ResponseLetter x)) :
      Monotone (Mixed d part) :=
    fun _ _ hCD h i => ResponseCutMixedBound.mono (h i) (mul_le_mul_of_nonneg_right hCD (hP i))
  have hMixed (d : ι → x.H.E) (hd : D d) :
      ∃ C ≥ (1 : ℝ), ∀ part ∈ segments, Mixed d part C := by
    refine response_list_uniform segments (Mixed d) 1 (hMixedMono d) ?_
    intro part hPart
    obtain ⟨front, hp, hq⟩ := List.mem_flatMap.mp hPart
    have hSub := ((List.mem_tails _ _).mp hq).sublist.trans ((List.mem_inits _ _).mp hp).sublist
    exact hMix _ (hRun D (by simp) part hSub d hd)
  let First (tail : List (ℝ → ResponseLetter x)) (C : ℝ) : Prop :=
    match tail with
    | [] => True
    | f :: rear =>
      (∀ len, ∃ U : Unitary x.H x.H, f len = Sum.inl U) ∨
      ∃ d : ι → x.H.E,
        (∀ i g, f (L i) = Sum.inr g → Graph (w.Φ g).operator (run rear v i) (d i)) ∧
        ∀ part ∈ segments, Mixed d part C
  have hFirstMono (tail : List (ℝ → ResponseLetter x)) : Monotone (First tail) := by
    intro C E hCE h
    cases tail with
    | nil => trivial
    | cons f rear =>
      rcases h with h | ⟨d, hg, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, hg, fun part hp => hMixedMono d part hCE (hm part hp)⟩
  obtain ⟨C, hC, hFirst⟩ := response_list_uniform l.tails First 1 hFirstMono (by
    intro tail hTail
    have hSub := ((List.mem_tails _ _).mp hTail).sublist
    cases tail with
    | nil => exact ⟨1, le_rfl, trivial⟩
    | cons f rear =>
      rcases hLetter f (hSub.subset List.mem_cons_self) with ⟨T, hT⟩ | ⟨z, hz⟩ | ⟨z, t, hAbs, ht⟩
      · exact ⟨1, le_rfl, Or.inl (fun len => ⟨_, hT len⟩)⟩
      · exact ⟨1, le_rfl, Or.inl (fun len => ⟨_, hz len⟩)⟩
      · have hA := hRun A (by simp) rear ((List.sublist_cons_self _ _).trans hSub) v hv
        obtain ⟨d, hd, hg⟩ := hGen _ hA z t hAbs
        obtain ⟨C, hC, hm⟩ := hMixed d hd
        refine ⟨C, hC, Or.inr ⟨d, ?_, hm⟩⟩
        intro i g hEq
        rw [ht] at hEq
        cases hEq
        exact hg i)
  have hAccess (i : ι) (front rear : List (ResponseLetter x)) (g : Amp)
      (hSplit : s.flatMap (responseActualMarkLetters w (L i)) = front ++ Sum.inr g :: rear) :
      ∃ d, Graph (w.Φ g).operator (responseWordUnitary w 0 rear (v i)) d ∧
        ResponseCutMixedBound x S d (C * P i) ∧
        ∀ (pre suffix : List (ResponseLetter x)) (f : Amp),
          front = pre ++ Sum.inr f :: suffix →
          ResponseCutMixedBound x S (responseWordUnitary w 0 suffix d) (C * P i) := by
    obtain ⟨pre, suf, f, he, hpre, hf, hsuf⟩ :=
      plannedPairs_split l (L i) front rear g ((hEval (L i)).trans hSplit)
    have hTail : f :: suf ∈ l.tails := (List.mem_tails _ _).mpr ⟨pre, he.symm⟩
    rcases hFirst _ hTail with hUnit | ⟨d, hg, hm⟩
    · obtain ⟨U, hU⟩ := hUnit (L i)
      rw [hU] at hf
      cases hf
    · refine ⟨d i, ?_, ?_, ?_⟩
      · simpa only [run, hsuf] using hg i g hf
      · have hEmpty : [] ∈ segments := List.mem_flatMap.mpr
          ⟨l, (List.mem_inits _ _).mpr List.prefix_rfl,
            (List.mem_tails _ _).mpr ⟨l, List.append_nil l⟩⟩
        exact hm [] hEmpty i
      · intro before suffix gen hEq
        obtain ⟨p, r, f', he', _, _, hr⟩ :=
          plannedPairs_split pre (L i) before suffix gen (hpre.trans hEq)
        have hSegment : r ∈ segments := List.mem_flatMap.mpr
          ⟨pre, (List.mem_inits _ _).mpr ⟨f :: suf, he.symm⟩,
            (List.mem_tails _ _).mpr ⟨p ++ [f'], by simpa only [List.append_assoc, List.singleton_append]
              using he'.symm⟩⟩
        simpa only [run, hr] using hm r hSegment i
  obtain ⟨K, hK, hPair⟩ := response_pair_of_mixed w a S B hx hF s
  refine ⟨K * C, one_le_mul_of_one_le_of_one_le hK hC, fun i => ?_⟩
  rw [show K * C * (L i)^(23/15 : ℝ) * P i = K * (L i)^(23/15 : ℝ) * (C * P i) by ac_rfl]
  refine hPair (hL i) (v i) ?_ ?_
  · intro front rear g hSplit
    obtain ⟨d, hg, _⟩ := hAccess i front rear g hSplit
    exact ⟨d, hg⟩
  · intro front rear g hSplit z hz
    obtain ⟨d, hg, hm⟩ := hAccess i front rear g hSplit
    rwa [graphUnique hz hg]

end QG.Scalar.Fields
