import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeEntrance
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentTwist
import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Scalar.Geometry.Flow.CutAmplitudeEnergyGraph
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Fixed-scale one-insertion bounds from the literal signed returns of
the reached probe increments. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_moment_graph_spectral responseMomentMultiplier from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private physicalWait_zero from QG.Scalar.Fields.Reconstruction.SourceFlight
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private responseActualMarkLetters responseExperimentLetters_valid responseWordUnitary_append
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_labLetter_cases response_labLiteralStones from QG.Scalar.Fields.Probes.Moments.ResponseCutSuffix
open private response_labSuffix from QG.Scalar.Fields.Probes.Moments.ResponseLabInsertion

open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c}

-- The vector is physical. Both graph values use the original cut coordinates.
def ResponseCutMixedBound (x : Realized c) (S : Sectors x.H) (v : x.H.E) (M : ℝ) : Prop :=
  ∃ z m, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm v) z ∧
    ResponseMomentGraph S 2 (x.J.symm v) m ∧ ‖z‖ + ‖m‖ ≤ M

private theorem ResponseCutMixedBound.mono
    {S : Sectors x.H} {v : x.H.E} {M N : ℝ}
    (hv : ResponseCutMixedBound x S v M) (h : M ≤ N) : ResponseCutMixedBound x S v N := by
  obtain ⟨z, m, hz, hm, hn⟩ := hv
  exact ⟨z, m, hz, hm, hn.trans h⟩

private theorem ResponseCutMixedBound.add
    {S : Sectors x.H} {u v : x.H.E} {M N : ℝ}
    (hu : ResponseCutMixedBound x S u M) (hv : ResponseCutMixedBound x S v N) :
    ResponseCutMixedBound x S (u + v) (M + N) := by
  obtain ⟨z, m, hz, hm, hzM⟩ := hu
  obtain ⟨y, n, hy, hn, hyN⟩ := hv
  let G := response_moment_graph_spectral S 2
  rw [ResponseCutMixedBound, map_add]
  refine ⟨z + y, m + n, graph_add (x := x) hz hy, ?_, ?_⟩
  · exact (G _ _).mpr (graph_add (x := x) ((G _ _).mp hm) ((G _ _).mp hn))
  · exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
      ((add_add_add_comm ‖z‖ ‖y‖ ‖m‖ ‖n‖).trans_le (add_le_add hzM hyN))

private theorem ResponseCutMixedBound.sub
    {S : Sectors x.H} {u v : x.H.E} {M N : ℝ}
    (hu : ResponseCutMixedBound x S u M) (hv : ResponseCutMixedBound x S v N) :
    ResponseCutMixedBound x S (u - v) (M + N) := by
  have hNeg : ResponseCutMixedBound x S (-v) N := by
    obtain ⟨z, m, hz, hm, hN⟩ := hv
    let G := response_moment_graph_spectral S 2
    rw [ResponseCutMixedBound, map_neg]
    refine ⟨-z, -m, ?_, ?_, by simpa only [norm_neg] using hN⟩
    · exact graphMem.mpr (((S.fock c.hbar).energy.power (1 / 2)).graph.neg_mem (graphMem.mp hz))
    · apply (G _ _).mpr
      exact graphMem.mpr (((responseMomentObservable.spectral S).mult
        (responseMomentMultiplier 2)).graph.neg_mem (graphMem.mp ((G _ _).mp hm)))
  rw [sub_eq_add_neg]
  exact hu.add hNeg

private theorem response_wait_comp (s t : ℝ) (v : x.H.E) :
    x.wait s (x.wait t v) = x.wait (s + t) v := by
  change x.D.S.act (.wait s) (x.D.S.act (.wait t) v) = x.D.S.act (.wait (s + t)) v
  exact x.D.S.wait_add s t v

/-- At the end of a word, later bare waits combine to a single signed
date. Each intervening probe is charged only on its increment at the
actual reached column. No intermediate word needs to propagate an
ordinary graph of order 23/15. -/
theorem response_waited_word_mixed (w : Field x) (S : Sectors x.H)
    (letters : List (ResponseLetter x)) (v : x.H.E) {M P : ℝ} (hP : 0 ≤ P)
    (hBase : ∀ t : ℝ, ResponseCutMixedBound x S (x.wait t v) M)
    (hValid : ∀ f, Sum.inr f ∈ letters → Amplitude f)
    (hConst : ∀ (front rear : List (ResponseLetter x)) (U : Unitary x.H x.H),
      letters = front ++ Sum.inl U :: rear →
      (∃ s : ℝ, U = x.wait s) ∨
        ∀ t : ℝ, let z := responseWordUnitary w 0 rear v
          ResponseCutMixedBound x S (x.wait t (U z - z)) P) :
    ∀ t : ℝ, ResponseCutMixedBound x S (x.wait t (responseWordUnitary w 0 letters v))
      (M + (letters.length : ℝ) * P) := by
  induction letters with
  | nil =>
    intro t
    simpa [responseWordUnitary] using hBase t
  | cons i tail ih =>
    have hTail := ih (fun f hf => hValid f (List.mem_cons_of_mem _ hf))
      (fun front rear U h => hConst (i :: front) rear U (congrArg (List.cons i) h))
    intro t
    have hWiden : M + (tail.length : ℝ) * P ≤ M + ((i :: tail).length : ℝ) * P := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith only [hP]
    change ResponseCutMixedBound x S
      (x.wait t (responseLetterUnitary w 0 i (responseWordUnitary w 0 tail v))) _
    cases i with
    | inr f =>
      rw [responseLetterUnitary, fieldLine_zero w (hValid f List.mem_cons_self)]
      exact (hTail t).mono hWiden
    | inl U =>
      change ResponseCutMixedBound x S (x.wait t (U (responseWordUnitary w 0 tail v))) _
      rcases hConst [] tail U rfl with ⟨s, rfl⟩ | hInc
      · rw [response_wait_comp]
        exact (hTail (t + s)).mono hWiden
      · let z := responseWordUnitary w 0 tail v
        have he : x.wait t (U z) = x.wait t z + x.wait t (U z - z) := by
          rw [map_sub]
          abel
        rw [he]
        exact ((hTail t).add (hInc t)).mono (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring_nf; exact le_rfl)

/-- At the second signed wait, the unaffected term is exactly the
registered first return at the sum of the two dates. -/
theorem response_second_wait_mixed_of_increment (w : Field x) (S : Sectors x.H)
    (b : Label) {L : ℝ} {u : x.H.E} {M N : ℝ} (t s : ℝ)
    (hBase : ResponseCutMixedBound x S (x.wait (s + t) (x.F.scaling L u)) M)
    (hInc : let v := x.wait t (x.F.scaling L u)
      ResponseCutMixedBound x S
        (x.wait s (w.W (responseProbe L (amplitude c.hbar b)) v - v)) N) :
    ResponseCutMixedBound x S
      (x.wait s (w.W (responseProbe L (amplitude c.hbar b)) (x.wait t (x.F.scaling L u))))
      (M + N) := by
  let v := x.wait t (x.F.scaling L u)
  let z := w.W (responseProbe L (amplitude c.hbar b)) v
  have hBase' : ResponseCutMixedBound x S (x.wait s v) M := by
    rwa [show x.wait s v = x.wait (s + t) (x.F.scaling L u) from response_wait_comp s t _]
  have h := hBase'.add hInc
  change ResponseCutMixedBound x S (x.wait s v + x.wait s (z - v)) (M + N) at h
  rwa [map_sub, add_comm (x.wait s v), sub_add_cancel] at h

/-- The probe increment costs only the two incoming graph values when
there is no intervening wait. -/
theorem response_literal_probe_increment_mixed (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (b : Label) {L : ℝ} (hL : 0 < L) :
    ∃ C ≥ (0 : ℝ), ∀ (v : x.H.E) {M : ℝ}, ResponseCutMixedBound x S v M →
      ResponseCutMixedBound x S (w.W (responseProbe L (amplitude c.hbar b)) v - v) (C * M) := by
  obtain ⟨D, hD, hProbe⟩ := response_literal_probe_mixed_price w a S B hx b hL
  refine ⟨D + 1, by positivity, fun v M hv => ?_⟩
  obtain ⟨z, m, hz, hm, hn⟩ := hv
  obtain ⟨p, q, hp, hq, hPQ⟩ := hProbe hz hm
  have hOut : ResponseCutMixedBound x S (w.W (responseProbe L (amplitude c.hbar b)) v) (D * M) :=
    ⟨p, q, by simpa only [LinearIsometryEquiv.apply_symm_apply] using hp,
      by simpa only [LinearIsometryEquiv.apply_symm_apply] using hq,
      hPQ.trans (mul_le_mul_of_nonneg_left hn (zero_le_one.trans hD))⟩
  exact (hOut.sub ⟨z, m, hz, hm, hn⟩).mono (by rw [add_mul, one_mul])

/-- The original spectral return consumes a critical-order graph of a
probe increment with the same constant at every signed date. -/
theorem response_probe_increment_mixed_of_spectral (S : Sectors x.H) {M : ℝ}
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23 / 15)) v y →
      ResponseCutMixedBound x S (x.wait t (x.energyMap.symm v)) (M * ‖y‖))
    {v : x.H.E} {N : ℝ} (hM : 0 ≤ M)
    (hv : x.F.energy.graphBound (23 / 15) (x.energyMap v) N) :
    ∀ t : ℝ, ResponseCutMixedBound x S (x.wait t v) (M * N) := by
  obtain ⟨y, hy, hn⟩ := hv
  intro t
  have hr := hReturn t (x.energyMap v) y hy
  rw [LinearIsometryEquiv.symm_apply_apply] at hr
  exact hr.mono (mul_le_mul_of_nonneg_left hn hM)

/-- A bound on the affected column at every reached probe of the actual
marked experiment. The remainder of the word enters through a single
signed wait. The bound must be uniform over the original incident cuts. -/
def ResponseFiniteBandProbeIncrementPrice (w : Field x) (s : TestsAtMarks)
    (S : Sectors x.H) (L C : ℝ) : Prop :=
  ∀ (front rear : List (ResponseLetter x)) (b : Label),
    s.flatMap (responseActualMarkLetters w L) =
      front ++ Sum.inl (w.W (responseProbe L (amplitude c.hbar b))) :: rear →
    ∀ (n : ℕ) (u y : x.H.E), x.F.energy.P (band freq n) u = u →
      Graph (x.F.energy.power (23 / 15)) u y →
      ∀ t : ℝ,
        let v := responseWordUnitary w 0 rear (x.F.scaling L u)
        ResponseCutMixedBound x S
          (x.wait t (w.W (responseProbe L (amplitude c.hbar b)) v - v)) (C * ‖y‖)

/-- Reached probe increment returns and the registered first wait supply
the mixed graph at every insertion of the literal stored word. -/
theorem response_momentSuffix_of_probe_increments (w : Field x) (s : TestsAtMarks)
    (S : Sectors x.H) {L M P : ℝ} (hL : 0 < L) (hP : 0 ≤ P)
    (hFirst : ∀ (t : ℝ) (u y : x.H.E), Graph (x.F.energy.power (23 / 15)) u y →
      ResponseCutMixedBound x S (x.wait t (x.F.scaling L u)) (M * ‖y‖))
    (hProbe : ResponseFiniteBandProbeIncrementPrice w s S L P) :
    let k := (s.flatMap (responseActualMarkLetters w L)).length
    ResponseFiniteBandMomentSuffixPrice w s S L (M + (k : ℝ) * P) := by
  intro k front rear f he n u y hu hy
  obtain ⟨front', rear', hLab, hRear⟩ := response_labSuffix w L s he
  let letters := s.flatMap (responseActualMarkLetters w L)
  have hMem (i : ResponseLetter x) (hi : i ∈ rear') : i ∈ letters := by
    change i ∈ s.flatMap (responseActualMarkLetters w L)
    rw [hLab]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)
  have hValid (g : Amp) (hg : Sum.inr g ∈ rear') : Amplitude g :=
    responseExperimentLetters_valid w hL s (.inr g)
      (List.mem_cons_of_mem _ (List.mem_append_left _ (hMem _ hg)))
  have hConst (left right : List (ResponseLetter x)) (U : Unitary x.H x.H)
      (h : rear' = left ++ Sum.inl U :: right) :
      (∃ t : ℝ, U = x.wait t) ∨
        ∀ t : ℝ, let v := responseWordUnitary w 0 right (x.F.scaling L u)
          ResponseCutMixedBound x S (x.wait t (U v - v)) (P * ‖y‖) := by
    have hU : Sum.inl U ∈ rear' := by rw [h]; exact List.mem_append_right _ List.mem_cons_self
    rcases response_labLetter_cases w L s _ (hMem _ hU) with ⟨t, ht⟩ | ⟨b, hb⟩ | ⟨_, _, hk⟩
    · exact Or.inl ⟨t, Sum.inl.inj ht⟩
    · have hEq := Sum.inl.inj hb
      rw [hEq]
      apply Or.inr
      apply hProbe (front' ++ Sum.inr f :: left) right b _ n u y hu hy
      rw [hLab, h, List.append_assoc]
      simp only [List.cons_append]
      rw [hEq]
    · cases hk
  have hBound := response_waited_word_mixed w S rear' (x.F.scaling L u)
    (mul_nonneg hP (norm_nonneg y)) (fun t => hFirst t u y hy) hValid hConst 0
  rw [physicalWait_zero] at hBound
  have hLen : rear'.length ≤ k := by
    dsimp only [k]
    rw [hLab, List.length_append, List.length_cons]
    omega
  have hOut := hBound.mono (show M * ‖y‖ + (rear'.length : ℝ) * (P * ‖y‖) ≤
      (M + (k : ℝ) * P) * ‖y‖ by
    rw [add_mul, mul_assoc]
    gcongr)
  rw [hRear, responseWordUnitary_append]
  exact hOut

/-- At each fixed scale, the original spectral entrance and signed
return, together with the reached probe increment price, yield the
strong slope with its order-23/15 bound. -/
theorem response_slope_of_probe_increment_returns (w : Field x) (s : TestsAtMarks)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    {L K M P : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hEntry : ∀ u y : x.H.E, Graph (x.F.energy.power (23 / 15)) u y →
      x.F.energy.graphBound (23 / 15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖))
    (hReturn : ∀ (t : ℝ) (v y : x.H.E), Graph (x.F.energy.power (23 / 15)) v y →
      ResponseCutMixedBound x S (x.wait t (x.energyMap.symm v)) (M * ‖y‖))
    (hProbe : ResponseFiniteBandProbeIncrementPrice w s S L P) :
    ∃ C ≥ (0 : ℝ), ResponseFiniteBandStoneBounds w s L C ∧
      let D (v : x.H.E) := deriv (fun b => quantumResponse w s L b v) 0
      SlopeAt w s L D ∧ ∀ v y, Graph (x.F.energy.power (23 / 15)) v y →
        ‖D v‖ ≤ ((responseExperimentLetters w L s).length : ℝ) * (C * ‖y‖) := by
  obtain ⟨N, hN, hFirst⟩ := response_first_wait_mixed_of_spectral_entrance S hK hM hEntry hReturn
  have hSuffix := response_momentSuffix_of_probe_increments w s S hL hP hFirst hProbe
  obtain ⟨C, hC, hStone, _⟩ :=
    response_finiteBandStone_of_momentSuffix w s a S B hx hL (by positivity) hSuffix
  exact ⟨C, hC, hStone, responseSlope_of_finiteBandInsertions w s hL hC hStone⟩

private theorem response_cutWord_control (w : Field x) (letters : List (ResponseLetter x))
    (hValid : ∀ f, Sum.inr f ∈ letters → Amplitude f)
    (hConst : ∀ U, Sum.inl U ∈ letters →
      GraphControl x.F.energy ((x.J.trans U).trans x.J.symm)) :
    GraphControl x.F.energy ((x.J.trans (responseWordUnitary w 0 letters)).trans x.J.symm) := by
  induction letters with
  | nil =>
    have hId : ((x.J.trans (responseWordUnitary w 0 [])).trans x.J.symm) =
        LinearIsometryEquiv.refl ℂ x.H.E := by
      ext v
      exact x.J.symm_apply_apply v
    rw [hId]
    exact QG.Witness.identityControl _
  | cons i tail ih =>
    have hTail := ih (fun f hf => hValid f (List.mem_cons_of_mem _ hf))
      (fun U hU => hConst U (List.mem_cons_of_mem _ hU))
    cases i with
    | inl U =>
      have hEq : ((x.J.trans (responseWordUnitary w 0 (Sum.inl U :: tail))).trans x.J.symm) =
          (((x.J.trans (responseWordUnitary w 0 tail)).trans x.J.symm).trans
            ((x.J.trans U).trans x.J.symm)) := by
        ext v
        simp only [responseWordUnitary, responseLetterUnitary, LinearIsometryEquiv.trans_apply,
          LinearIsometryEquiv.apply_symm_apply]
      rw [hEq]
      exact QG.Canonical.graphControl_trans hTail (hConst U List.mem_cons_self)
    | inr f =>
      have hEq : ((x.J.trans (responseWordUnitary w 0 (Sum.inr f :: tail))).trans x.J.symm) =
          (x.J.trans (responseWordUnitary w 0 tail)).trans x.J.symm := by
        ext v
        simp only [responseWordUnitary, responseLetterUnitary, LinearIsometryEquiv.trans_apply,
          fieldLine_zero w (hValid f List.mem_cons_self)]
      exact hEq.symm ▸ hTail

private theorem response_cutWait_graphControl {f : Factors x} (h : Assigned x f) (t : ℝ) :
    GraphControl x.F.energy ((x.J.trans (x.wait t)).trans x.J.symm) := by
  let T := x.J.trans x.energyMap
  let F := lowerClock_freeUnitary x t
  have hFree : GraphControl x.F.energy F := by
    intro p hp
    refine ⟨p, 1, hp, one_pos, fun v => ?_⟩
    obtain ⟨hz, hn⟩ := response_free_energyGraph p t (show
      Graph (x.F.energy.power p) (v : x.H.E) (x.F.energy.power p v) from ⟨v.property, rfl⟩)
    exact ⟨_, hz, by simpa only [one_mul] using hn.le⟩
  have hEq : ((x.J.trans (x.wait t)).trans x.J.symm) = ((T.trans F).trans T.symm) :=
    LinearIsometryEquiv.ext (response_cut_wait_spectral x t)
  rw [hEq]
  exact QG.Canonical.graphControl_trans
    (QG.Canonical.graphControl_trans h.2.2.2.1 hFree) h.2.2.2.2

private theorem response_literal_probe_graphControl (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (hF : x.F = S.fock c.hbar) (b : Label) {L : ℝ} (hL : 0 < L) :
    GraphControl x.F.energy ((x.J.trans (w.W (responseProbe L (amplitude c.hbar b)))).trans x.J.symm) := by
  let f := responseProbe L (amplitude c.hbar b)
  have hf (m : ℕ) := response_scaled_label_weight (c := c) b hL L⁻¹ m
  have hEq : ((x.J.trans (w.W f)).trans x.J.symm) = a.W S B f := by
    ext v
    have h := congrArg x.J.symm (field_action x a S B hx w (hf 0).1 v)
    simpa only [f, responseProbe, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply] using h
  change GraphControl x.F.energy ((x.J.trans (w.W f)).trans x.J.symm)
  rw [hEq, hF]
  exact QG.Scalar.Geometry.cutAmplitude_energy_graphControl a S B (hf 0).1 (fun m => (hf m).2.1)

/-- At every actual insertion of a finite stored word, the assigned
control of the maps gives a polynomial bound in the original incident
energy cap, including any number of preceding marks. -/
theorem response_literal_suffix_cut_graph_of_cap (w : Field x) (s : TestsAtMarks) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) {L : ℝ} (hL : 0 < L)
    {front rear : List (ResponseLetter x)} {g : Amp}
    (he : responseExperimentLetters w L s = front ++ Sum.inr g :: rear) {p : ℝ} (hp : 0 ≤ p) :
    ∃ q ≥ (0 : ℝ), ∃ C > (0 : ℝ), ∀ {R : ℝ}, 0 ≤ R →
      ∀ {u : x.H.E}, boundedEnergy x R u →
        x.F.energy.graphBound p (x.J.symm (responseWordUnitary w 0 rear u))
          (C * (1 + R) ^ q * ‖u‖) := by
  obtain ⟨front', rear', hLab, hRear⟩ := response_labSuffix w L s he
  have hMem (i : ResponseLetter x) (hi : i ∈ rear') :
      i ∈ s.flatMap (responseActualMarkLetters w L) := by
    rw [hLab]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hi)
  have hValid (f' : Amp) (hf' : Sum.inr f' ∈ rear') : Amplitude f' :=
    responseExperimentLetters_valid w hL s (.inr f')
      (List.mem_cons_of_mem _ (List.mem_append_left _ (hMem _ hf')))
  have hConst (U : Unitary x.H x.H) (hU : Sum.inl U ∈ rear') :
      GraphControl x.F.energy ((x.J.trans U).trans x.J.symm) := by
    rcases response_labLetter_cases w L s _ (hMem _ hU) with ⟨t, ht⟩ | ⟨b, hb⟩ | ⟨_, _, hk⟩
    · cases ht
      exact response_cutWait_graphControl h t
    · cases hb
      exact response_literal_probe_graphControl w a S B hx hF b hL
    · cases hk
  let A := x.F.energy
  let T := x.J.trans x.energyMap
  have hMap : GraphControl A x.energyMap := by
    rw [h.1]
    exact QG.Canonical.graphControl_trans
      (hFactors f.particle (by simp)).2 (hFactors f.radial (by simp)).1
  have hScale : GraphControl A (x.F.scaling L) := by
    intro r hr
    refine ⟨r, (max 1 L⁻¹) ^ r, hr, Real.rpow_pos_of_pos (by positivity) _, fun v => ?_⟩
    let u : x.H.E := v
    let y : x.H.E := A.power r v
    have hv : Graph (x.F.energy.power r) u y := ⟨v.property, rfl⟩
    change x.F.energy.graphBound r (x.F.scaling L u) ((max 1 L⁻¹) ^ r * ‖y‖)
    rw [hF] at hv ⊢
    exact sharpReturn_scaling_power c S hL hr hv
  have hInit := QG.Canonical.graphControl_trans
    (QG.Canonical.graphControl_trans hScale hMap) h.2.2.2.2
  have hCon := QG.Canonical.graphControl_trans hInit (response_cutWord_control w rear' hValid hConst)
  obtain ⟨q, C, hq, hC, hOut⟩ := hCon p hp
  refine ⟨q, hq, C, hC, fun {R} hR {u} hu => ?_⟩
  obtain ⟨v, hv, hvN⟩ := reached_wait_capped_power A (freeOrbit x.F c.quantum).positive hR hq hu
  obtain ⟨z, hz, hzn⟩ := hOut ⟨u, hv.1⟩
  rw [hv.2] at hzn
  have hApply :
      (((((x.F.scaling L).trans x.energyMap).trans T.symm).trans
        ((x.J.trans (responseWordUnitary w 0 rear')).trans x.J.symm)) u) =
      x.J.symm (responseWordUnitary w 0 rear u) := by
    rw [hRear, responseWordUnitary_append]
    simp only [T, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      responseWordUnitary, responseLetterUnitary]
    rfl
  exact ⟨z, hApply ▸ hz,
    hzn.trans ((mul_le_mul_of_nonneg_left hvN hC.le).trans_eq (mul_assoc _ _ _).symm)⟩

/-- The actual finite stored experiment is strongly differentiable at
zero on every bounded incident-energy vector under the assigned graph
controls. Insertion domains use the literal suffix in each case. -/
theorem response_literal_slope_of_cap (w : Field x) (s : TestsAtMarks) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (h : Assigned x f)
    (hFactors : QG.Canonical.FactorBounds f) {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    {u : x.H.E} (hu : boundedEnergy x R u) :
    DifferentiableAt ℝ (fun b : ℝ => quantumResponse w s L b u) 0 := by
  let letters := responseExperimentLetters w L s
  obtain ⟨_, _, hStone⟩ := response_labLiteralStones w a S B hx s hL
  have hSuffix (front rear : List (ResponseLetter x)) (g : Amp)
      (he : letters = front ++ Sum.inr g :: rear) :
      responseWordUnitary w 0 rear u ∈ (w.Φ g).operator.domain := by
    obtain ⟨_, _, _, _, hPrice⟩ :=
      response_literal_suffix_cut_graph_of_cap w s a S B hx hF h hFactors hL he zero_le_one
    obtain ⟨z, hz, _⟩ := hPrice hR hu
    rw [hF] at hz
    obtain ⟨front', rear', hLab, _⟩ := response_labSuffix w L s he
    have hg : Sum.inr g ∈ s.flatMap (responseActualMarkLetters w L) := by
      rw [hLab]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, hd, _⟩ := hStone g hg _ z hz
    exact hd.1
  have hGraph (tail : List (ResponseLetter x))
      (hp : ∃ front, letters = front ++ tail) : ResponseWordGraph w u tail := by
    obtain ⟨front, hFront⟩ := hp
    induction tail generalizing front with
    | nil => trivial
    | cons i rest ih =>
      refine ⟨?_, ih (front ++ [i]) (by simpa only [List.append_assoc, List.cons_append,
        List.nil_append] using hFront)⟩
      cases i with
      | inl U => trivial
      | inr g => exact hSuffix front rest g hFront
  have hDeriv := responseWord_differentiableAt w u letters
    (responseExperimentLetters_valid w hL s) (hGraph letters ⟨[], rfl⟩)
  simpa only [letters, responseExperimentLetters_apply w hL] using hDeriv

end QG.Scalar.Fields
