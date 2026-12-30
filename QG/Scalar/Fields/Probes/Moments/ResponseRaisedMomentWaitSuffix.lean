import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentTwist
import QG.Scalar.Fields.Probes.Moments.ResponseMomentStoneSuffix

/-! Reduce the literal suffix prices to the reached signed waits and the
initial cut comparison at fixed dilation. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel QG.Boson Recognition QG.Spectral
open private responseActualMarkLetters responseWordUnitary_append responseExperimentLetters_valid
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_labLetter_cases response_list_uniform from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord

variable {c : Constants} {x : Realized c}

/-- The two graph prices are needed immediately after each actual signed
wait on the reached laboratory vector. The intervening literal probes
and zero-strength kicks propagate the summed graph values. The
initial cut comparison is taken after the incoming dilation. -/
theorem response_finiteBandStone_of_reached_waits (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {L K M : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hInitial : ∀ u y : x.H.E, Graph (x.F.energy.power (23 / 15)) u y →
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm u) z ∧
        ResponseMomentGraph S 2 (x.J.symm u) m ∧ ‖z‖ + ‖m‖ ≤ K * ‖y‖)
    (hWait : ∀ (front rear : List (ResponseLetter x)) (t : ℝ),
      s.flatMap (responseActualMarkLetters w L) = front ++ Sum.inl (x.wait t) :: rear →
      ∀ (n : ℕ) (u y : x.H.E), x.F.energy.P (band freq n) u = u →
      Graph (x.F.energy.power (23 / 15)) u y →
      let v := x.J.symm (x.wait t (responseWordUnitary w 0 rear (x.F.scaling L u)))
      ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z ∧
        ResponseMomentGraph S 2 v m ∧ ‖z‖ + ‖m‖ ≤ M * ‖y‖) :
    ∃ C ≥ (0 : ℝ), ResponseFiniteBandStoneBounds w s L C ∧
      SlopeAt w s L (fun v => deriv (fun b => quantumResponse w s L b v) 0) := by
  let E := (S.fock c.hbar).energy
  let letters := s.flatMap (responseActualMarkLetters w L)
  let P (i : ResponseLetter x) (C : ℝ) : Prop :=
    match i with
    | .inl U => (∃ t : ℝ, U = x.wait t) ∨ (∀ {v z m : x.H.E},
        Graph (E.power (1 / 2)) (x.J.symm v) z → ResponseMomentGraph S 2 (x.J.symm v) m →
        ∃ z' m', Graph (E.power (1 / 2)) (x.J.symm (U v)) z' ∧
          ResponseMomentGraph S 2 (x.J.symm (U v)) m' ∧ ‖z'‖ + ‖m'‖ ≤ C * (‖z‖ + ‖m‖))
    | .inr _ => True
  have hMono (i : ResponseLetter x) : Monotone (P i) := by
    intro C D hCD hi
    cases i with
    | inr _ => trivial
    | inl U =>
      rcases hi with hi | hi
      · exact Or.inl hi
      · refine Or.inr fun {v z m} hz hm => ?_
        obtain ⟨z', m', hz', hm', hn⟩ := hi hz hm
        exact ⟨z', m', hz', hm', hn.trans (mul_le_mul_of_nonneg_right hCD (by positivity))⟩
  have hLetter (i : ResponseLetter x) (hi : i ∈ letters) : ∃ C ≥ (1 : ℝ), P i C := by
    rcases response_labLetter_cases w L s i hi with ⟨t, rfl⟩ | ⟨b, rfl⟩ | ⟨b, sign, rfl⟩
    · exact ⟨1, le_rfl, Or.inl ⟨t, rfl⟩⟩
    · obtain ⟨C, hC, hProbe⟩ := response_literal_probe_mixed_price w a S B hx b hL
      refine ⟨C, hC, Or.inr fun {v z m} hz hm => ?_⟩
      simpa only [x.J.apply_symm_apply] using hProbe hz hm
    · exact ⟨1, le_rfl, trivial⟩
  obtain ⟨C, hC, hLetters⟩ := response_list_uniform letters P 1 hMono hLetter
  let D := (max 1 L⁻¹) ^ (23 / 15 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let N := max (K * D) M
  have hN : 0 ≤ N := hM.trans (le_max_right _ _)
  have hC₀ := zero_le_one.trans hC
  have hWord (n : ℕ) (u y : x.H.E) (hBand : x.F.energy.P (band freq n) u = u)
      (hy : Graph (x.F.energy.power (23 / 15)) u y) (rear : List (ResponseLetter x)) :
      ∀ (front : List (ResponseLetter x)), letters = front ++ rear →
      let v := x.J.symm (responseWordUnitary w 0 rear (x.F.scaling L u))
      ∃ z m, Graph (E.power (1 / 2)) v z ∧ ResponseMomentGraph S 2 v m ∧
        ‖z‖ + ‖m‖ ≤ C ^ rear.length * N * ‖y‖ := by
    induction rear with
    | nil =>
      intro front he
      have hScale : x.F.energy.graphBound (23 / 15) (x.F.scaling L u) (D * ‖y‖) := by
        rw [hF] at hy ⊢
        exact sharpReturn_scaling_power c S hL (by norm_num) hy
      obtain ⟨y', hy', hyn⟩ := hScale
      obtain ⟨z, m, hz, hm, hn⟩ := hInitial _ y' hy'
      refine ⟨z, m, hz, hm, hn.trans ?_⟩
      rw [List.length_nil, pow_zero, one_mul]
      calc
        _ ≤ K * (D * ‖y‖) := mul_le_mul_of_nonneg_left hyn hK
        _ = K * D * ‖y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    | cons i rear ih =>
      intro front he
      have hi : i ∈ letters := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
      have hTail : letters = (front ++ [i]) ++ rear := by
        simpa only [List.append_assoc, List.singleton_append] using he
      let v := responseWordUnitary w 0 rear (x.F.scaling L u)
      have hStep : ∃ z m,
          Graph (E.power (1 / 2)) (x.J.symm (responseLetterUnitary w 0 i v)) z ∧
          ResponseMomentGraph S 2 (x.J.symm (responseLetterUnitary w 0 i v)) m ∧
          ‖z‖ + ‖m‖ ≤ C * (C ^ rear.length * N * ‖y‖) := by
        cases i with
        | inl U =>
          rcases hLetters (.inl U) hi with ⟨t, rfl⟩ | hProbe
          · obtain ⟨z, m, hz, hm, hn⟩ := hWait front rear t he n u y hBand hy
            refine ⟨z, m, hz, hm, hn.trans ?_⟩
            have hPow : 1 ≤ C ^ rear.length := one_le_pow₀ hC
            calc
              M * ‖y‖ ≤ N * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
              _ ≤ C ^ rear.length * (N * ‖y‖) :=
                le_mul_of_one_le_left (by positivity) hPow
              _ = C ^ rear.length * N * ‖y‖ := by ring
              _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
          · obtain ⟨z, m, hz, hm, hn⟩ := ih (front ++ [.inl U]) hTail
            obtain ⟨z', m', hz', hm', hn'⟩ := hProbe hz hm
            exact ⟨z', m', hz', hm', hn'.trans (mul_le_mul_of_nonneg_left hn hC₀)⟩
        | inr f =>
          have hValid : Amplitude f := responseExperimentLetters_valid w hL s (.inr f)
            (List.mem_cons_of_mem _ (List.mem_append_left _ hi))
          obtain ⟨z, m, hz, hm, hn⟩ := ih (front ++ [.inr f]) hTail
          change ∃ z m, Graph (E.power (1 / 2)) (x.J.symm (w.W ((0 : ℝ) • f) v)) z ∧
            ResponseMomentGraph S 2 (x.J.symm (w.W ((0 : ℝ) • f) v)) m ∧
            ‖z‖ + ‖m‖ ≤ C * (C ^ rear.length * N * ‖y‖)
          rw [fieldLine_zero w hValid]
          exact ⟨z, m, hz, hm, hn.trans (le_mul_of_one_le_left (by positivity) hC)⟩
      obtain ⟨z, m, hz, hm, hn⟩ := hStep
      exact ⟨z, m, hz, hm, hn.trans_eq (by rw [List.length_cons, pow_succ']; ring)⟩
  apply response_finiteBandStone_of_momentSuffix w s a S B hx hL
    (show 0 ≤ C ^ letters.length * N by positivity)
  intro front rear f he n v y hBand hy
  obtain ⟨front', rear', hLab, hRear⟩ := response_labSuffix w L s he
  obtain ⟨z, m, hz, hm, hn⟩ := hWord n v y hBand hy rear' (front' ++ [.inr f])
    (by simpa only [List.append_assoc, List.singleton_append] using hLab)
  have hLength : rear'.length ≤ letters.length := by
    rw [show letters = front' ++ Sum.inr f :: rear' from hLab, List.length_append, List.length_cons]
    omega
  rw [hRear, responseWordUnitary_append]
  exact ⟨z, m, hz, hm, hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hLength) hN) (norm_nonneg _))⟩

end QG.Scalar.Fields
