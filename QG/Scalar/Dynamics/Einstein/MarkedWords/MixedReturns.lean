import QG.Scalar.Dynamics.Einstein.MarkedWords.MixedPair
import QG.Scalar.Dynamics.Einstein.MovingFrames.HighPairs
import QG.Scalar.Scattering.Delay.DelayGraphLimits

/-! The pair estimate from single waits on the first generator and on the reached increments. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private responseActualMarkLetters responseExperimentLetters_valid responseHistoryLetters_length
  responseInverseLetter
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private ResponseCutMixedBound.mono ResponseCutMixedBound.add response_wait_comp from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord
open private physicalWait_zero physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight
open private responseHistoryLetters_mem from QG.Scalar.Fields.Probes.Moments.ResponseSlopeDomains
open private response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private power_graph_of_projection from QG.Scalar.Scattering.Delay.DelayGraphLimits

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- On finite incident bands, price signed waits of duration at most `T * L` on a first generator
and on each reached literal probe increment. For each `T`, the constant is uniform in the
incident scale and band. -/
def ResponseMixedReturns (w : Field x) (S : Sectors x.H) (s : TestsAtMarks) (δ : ℝ) : Prop :=
  ∀ T ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
    ∀ v ∈ responseFiniteBands x.F.energy, (∀ᵐ r ∂x.F.energy.law v, L^δ ≤ r) →
    ∀ y, Graph (x.F.energy.power (46/15)) v y →
      let letters := s.flatMap (responseActualMarkLetters w L)
      let M := K * L^(23/15 : ℝ) * ‖y‖
      ∀ (front rear : List (ResponseLetter x)) (g : Amp),
        letters = front ++ Sum.inr g :: rear → ∀ z,
        Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z →
        (∀ t : ℝ, |t| ≤ T * L → ResponseCutMixedBound x S (x.wait t z) M) ∧
          (∀ (pre suffix : List (ResponseLetter x)) (U : Unitary x.H x.H),
            front = pre ++ Sum.inl U :: suffix →
            (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) →
            ∀ t : ℝ, |t| ≤ T * L → ResponseCutMixedBound x S
              (x.wait t (U (responseWordUnitary w 0 suffix z) -
                responseWordUnitary w 0 suffix z)) M)

private theorem response_literal_wait_or_probe (w : Field x) (s : TestsAtMarks) :
    ∃ A ≥ (0 : ℝ), ∀ L : ℝ, 0 ≤ L → ∀ U : Unitary x.H x.H,
      Sum.inl U ∈ s.flatMap (responseActualMarkLetters w L) →
      (∃ t : ℝ, |t| ≤ A * L ∧ U = x.wait t) ∨
      (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) := by
  obtain ⟨A, hA, hDates⟩ := response_list_uniform (s.flatMap Prod.fst)
    (fun u : Label × ℝ => fun D => |u.2| ≤ D) 0
    (fun _ _ _ hle hu => hu.trans hle) (fun u _ => ⟨|u.2|, abs_nonneg _, le_rfl⟩)
  refine ⟨A, hA, fun L hL U hU => ?_⟩
  obtain ⟨a, ha, hMark⟩ := List.mem_flatMap.mp hU
  simp only [responseActualMarkLetters, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_cons] at hMark
  have hDate (u : Label × ℝ) (hu : u ∈ a.1) : |L * u.2| ≤ A * L := by
    rw [abs_mul, abs_of_nonneg hL, mul_comm L]
    exact mul_le_mul_of_nonneg_right (hDates u (List.mem_flatMap.mpr ⟨a, ha, hu⟩)) hL
  rcases hMark with ⟨j, hj, he⟩ | hProbe | hj
  · rcases responseHistoryLetters_mem L a.1 j hj with ⟨u, hu, rfl⟩ | ⟨u, _, rfl⟩
    · have hInverse : (x.wait (L * u.2)).symm = x.wait (-(L * u.2)) :=
        LinearIsometryEquiv.ext (physicalWait_symm _)
      change Sum.inl (x.wait (L * u.2)).symm = Sum.inl U at he
      exact Or.inl ⟨-(L * u.2), by simpa only [abs_neg] using hDate u hu,
        (Sum.inl.inj he).symm.trans hInverse⟩
    · cases he
  · exact Or.inr ⟨a.2, List.mem_map.mpr ⟨a, ha, rfl⟩, Sum.inl.inj hProbe⟩
  · rcases responseHistoryLetters_mem L a.1 (Sum.inl U) hj with ⟨u, hu, he⟩ | ⟨_, _, he⟩
    · exact Or.inl ⟨L * u.2, hDate u hu, Sum.inl.inj he⟩
    · cases he

/-- The outer signed wait and all remaining waits fit within the same date budget. -/
private theorem response_waited_word_bounded_mixed (w : Field x) (S : Sectors x.H)
    (s : TestsAtMarks) (letters : List (ResponseLetter x)) (v : x.H.E)
    {A L T M P : ℝ} (hAL : 0 ≤ A * L) (hP : 0 ≤ P)
    (hBase : ∀ t : ℝ, |t| ≤ T * L → ResponseCutMixedBound x S (x.wait t v) M)
    (hValid : ∀ f, Sum.inr f ∈ letters → Amplitude f)
    (hConst : ∀ U : Unitary x.H x.H, Sum.inl U ∈ letters →
      (∃ t : ℝ, |t| ≤ A * L ∧ U = x.wait t) ∨
      (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))))
    (hInc : ∀ (front rear : List (ResponseLetter x)) (U : Unitary x.H x.H),
      letters = front ++ Sum.inl U :: rear →
      (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) →
      ∀ t : ℝ, |t| ≤ T * L → let z := responseWordUnitary w 0 rear v
        ResponseCutMixedBound x S (x.wait t (U z - z)) P) :
    ∀ t : ℝ, |t| + (letters.length : ℝ) * A * L ≤ T * L →
      ResponseCutMixedBound x S (x.wait t (responseWordUnitary w 0 letters v))
        (M + (letters.length : ℝ) * P) := by
  induction letters with
  | nil =>
    intro t ht
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero] at ht
    simpa [responseWordUnitary] using hBase t ht
  | cons i tail ih =>
    have hTail := ih (fun f hf => hValid f (List.mem_cons_of_mem _ hf))
      (fun U hU => hConst U (List.mem_cons_of_mem _ hU))
      (fun front rear U h => hInc (i :: front) rear U (congrArg (List.cons i) h))
    intro t ht
    have hBudget : |t| + (tail.length : ℝ) * A * L + A * L ≤ T * L := by
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using ht
    have hTailBudget : |t| + (tail.length : ℝ) * A * L ≤ T * L :=
      (le_add_of_nonneg_right hAL).trans hBudget
    have hWiden : M + (tail.length : ℝ) * P ≤ M + ((i :: tail).length : ℝ) * P := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith only [hP]
    change ResponseCutMixedBound x S
      (x.wait t (responseLetterUnitary w 0 i (responseWordUnitary w 0 tail v))) _
    cases i with
    | inr f =>
      rw [responseLetterUnitary, fieldLine_zero w (hValid f List.mem_cons_self)]
      exact ResponseCutMixedBound.mono (hTail t hTailBudget) hWiden
    | inl U =>
      change ResponseCutMixedBound x S (x.wait t (U (responseWordUnitary w 0 tail v))) _
      rcases hConst U List.mem_cons_self with ⟨q, hq, rfl⟩ | hProbe
      · have hSum : |t + q| + (tail.length : ℝ) * A * L ≤ T * L := by
          linarith only [abs_add_le t q, hq, hBudget]
        rw [response_wait_comp]
        exact ResponseCutMixedBound.mono (hTail (t + q) hSum) hWiden
      · have hTailNonneg : 0 ≤ (tail.length : ℝ) * A * L := by
          rw [mul_assoc]
          exact mul_nonneg (Nat.cast_nonneg _) hAL
        have hOuter := (le_add_of_nonneg_right hTailNonneg).trans hTailBudget
        let z := responseWordUnitary w 0 tail v
        have he : x.wait t (U z) = x.wait t z + x.wait t (U z - z) := by
          rw [map_sub]
          abel
        rw [he]
        refine ResponseCutMixedBound.mono
          (ResponseCutMixedBound.add (hTail t hTailBudget) (hInc [] tail U rfl hProbe t hOuter)) ?_
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        nlinarith

private theorem response_finite_band_integer_graph (m : ℕ) {v : x.H.E}
    (hv : v ∈ responseFiniteBands x.F.energy) :
    ∃ b, Graph (x.F.energy.power m) v b := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨W, _, hW⟩ := power_graph_of_projection x.F.energy (bandMeas freqMeas n)
    (p := (m : ℝ)) (C := (1 + (n : ℝ))^m) (by positivity) (fun e he => by
      have heN : |e| ≤ (n : ℝ) := by
        simpa only [freq, Complex.norm_real, Real.norm_eq_abs] using
          (show ‖freq e‖ ≤ (n : ℝ) from he)
      rw [Real.rpow_natCast, Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le 1 e).trans
        (by rw [abs_one]; exact add_le_add le_rfl heN)) _)
  have hg := hW v
  rw [hn] at hg
  exact ⟨W v, hg⟩

private theorem response_literal_word_length (w : Field x) (L : ℝ) (s : TestsAtMarks) :
    (s.flatMap (responseActualMarkLetters w L)).length = (s.map fun a => 4 * a.1.length + 1).sum := by
  have hMark (a : History × Label) : (responseActualMarkLetters w L a).length = 4 * a.1.length + 1 := by
    simp only [responseActualMarkLetters, List.length_append, List.length_map, List.length_reverse,
      List.length_cons, responseHistoryLetters_length]
    omega
  simp only [List.length_flatMap, hMark]

/-- The two insertions on the laboratory tail. Here every positive
power of the laboratory energy can absorb a sufficiently small power of L. -/
def ResponseTailPairs (w : Field x) (s : TestsAtMarks) (δ : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
    ∀ v ∈ responseFiniteBands x.F.energy, (∀ᵐ r ∂x.F.energy.law v, L^δ ≤ r) →
    ∀ y, Graph (x.F.energy.power (46/15)) v y →
      ResponsePairPrice w v (C * L^(46/15 : ℝ) * ‖y‖) (s.flatMap (responseActualMarkLetters w L))

/-- The finite-band laboratory estimate supplies the actual first graph.
The waited-word estimate prices each return to a second or mixed
insertion, with a fixed factor depending only on the marked word length. -/
theorem response_tail_pairs_of_returns (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {factors : Factors x} (h : Assigned x factors) (hFactors : FactorBounds factors)
    (s : TestsAtMarks) (hs : FixedList s) {δ : ℝ} (hReturns : ResponseMixedReturns w S s δ) :
    ResponseTailPairs w s δ := by
  obtain ⟨m, _, _, hLab⟩ := response_mid_laboratory w a S B hx hF h hFactors s hs
  obtain ⟨D, hD, hPair⟩ := response_pair_of_mixed w a S B hx hF s
  obtain ⟨A, hA, hLetters⟩ := response_literal_wait_or_probe w s
  let N := (s.map fun a => 4 * a.1.length + 1).sum
  let T := (N : ℝ) * A
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg N) hA
  obtain ⟨K, hK, hRet⟩ := hReturns T hT
  refine ⟨D * (1 + (N : ℝ)) * K, by positivity [zero_le_one.trans hD], ?_⟩
  intro L hL v hv hTail y hy
  let letters := s.flatMap (responseActualMarkLetters w L)
  let P := K * L^(23/15 : ℝ) * ‖y‖
  let M := (1 + (N : ℝ)) * P
  have hLp := zero_lt_one.trans_le hL
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hLp.le _)) (norm_nonneg y)
  have hLen : letters.length = N := response_literal_word_length w L s
  obtain ⟨b, hb⟩ := response_finite_band_integer_graph m hv
  have hFirst (front rear : List (ResponseLetter x)) (g : Amp)
      (hSplit : letters = front ++ Sum.inr g :: rear) :
      ∃ z, Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z := by
    obtain ⟨z, hz, _⟩ := hLab L hL front rear g hSplit v b hb
    exact ⟨z, hz⟩
  have hMixed (front rear : List (ResponseLetter x)) (g : Amp)
      (hSplit : letters = front ++ Sum.inr g :: rear) (z : x.H.E)
      (hz : Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z) :
      ResponseCutMixedBound x S z M ∧
        ∀ (pre suffix : List (ResponseLetter x)) (f : Amp),
        front = pre ++ Sum.inr f :: suffix →
        ResponseCutMixedBound x S (responseWordUnitary w 0 suffix z) M := by
    obtain ⟨hBase, hSteps⟩ := hRet L hL v hv hTail y hy front rear g hSplit z hz
    have hStart := hBase 0 (by simpa only [abs_zero] using mul_nonneg hT hLp.le)
    rw [physicalWait_zero] at hStart
    refine ⟨ResponseCutMixedBound.mono hStart
      (le_mul_of_one_le_left hP (le_add_of_nonneg_right (Nat.cast_nonneg N))), ?_⟩
    intro pre suffix f hFront
    have hSuffixLen : suffix.length ≤ N := by
      rw [hSplit, hFront] at hLen
      simp only [List.length_append, List.length_cons] at hLen
      omega
    have hMem (i : ResponseLetter x) (hi : i ∈ suffix) : i ∈ letters := by
      rw [hSplit, hFront]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    have hValid (f' : Amp) (hf' : Sum.inr f' ∈ suffix) : Amplitude f' :=
      responseExperimentLetters_valid w hLp s _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (hMem _ hf')))
    have hSuffixStep (left right : List (ResponseLetter x)) (U : Unitary x.H x.H)
        (hSuffix : suffix = left ++ Sum.inl U :: right) :
        (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) →
        ∀ t : ℝ, |t| ≤ T * L → ResponseCutMixedBound x S
          (x.wait t (U (responseWordUnitary w 0 right z) - responseWordUnitary w 0 right z)) P := by
      apply hSteps (pre ++ Sum.inr f :: left) right U
      rw [hFront, hSuffix]
      simp only [List.append_assoc, List.cons_append]
    have hBudget : |(0 : ℝ)| + (suffix.length : ℝ) * A * L ≤ T * L := by
      simp only [abs_zero, zero_add, T]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSuffixLen) hA) hLp.le
    have hBound := response_waited_word_bounded_mixed w S s suffix z (mul_nonneg hA hLp.le)
      hP hBase hValid (fun U hU => hLetters L hLp.le U (hMem _ hU)) hSuffixStep 0 hBudget
    rw [physicalWait_zero] at hBound
    apply ResponseCutMixedBound.mono hBound
    calc
      _ ≤ P + (N : ℝ) * P := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSuffixLen) hP)
      _ = M := by simp only [M, add_mul, one_mul]
  have hPrice := hPair hL v (M := M) hFirst hMixed
  have he : D * L^(23/15 : ℝ) * M = (D * (1 + (N : ℝ)) * K) * L^(46/15 : ℝ) * ‖y‖ := by
    dsimp only [M, P]
    rw [show (46/15 : ℝ) = 23/15 + 23/15 by norm_num, Real.rpow_add hLp]
    ring
  exact he ▸ hPrice

end QG.Scalar.Fields
