import QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
import QG.Scalar.Fields.Probes.Moments.ResponseLowBand
import QG.Scalar.Fields.Reconstruction.SourceFlight

/-! Fixed-dilation response slope domains in the registered energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private fieldLine_zero from QG.Scalar.Fields.Returns.Closing.RareReturnWord
open private physicalWait_symm from QG.Scalar.Fields.Reconstruction.SourceFlight
open private responseActualMarkLetters responseInverseLetter responseInverseLetter_valid
  responseWordUnitary_append responseKickAmplitude responseExperimentLetters_valid
  from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

variable {c : Constants} {x : Realized c}

private theorem responseWordGraph_of_preserves (w : Field x) (v : x.H.E)
    (letters : List (ResponseLetter x)) (P : Submodule ℂ x.H.E) (hv : v ∈ P)
    (hvalid : ∀ a ∈ letters, responseLetterValid a)
    (hConst : ∀ U, Sum.inl U ∈ letters → ∀ u ∈ P, U u ∈ P)
    (hGen : ∀ f, Sum.inr f ∈ letters → ∀ u ∈ P, u ∈ (w.Φ f).operator.domain) :
    ResponseWordGraph w v letters ∧ responseWordUnitary w 0 letters v ∈ P := by
  induction letters with
  | nil => exact ⟨trivial, hv⟩
  | cons a rest ih =>
    have hmem := List.mem_cons_self (a := a) (l := rest)
    obtain ⟨hRest, hOut⟩ := ih
      (fun a ha => hvalid a (List.mem_cons_of_mem _ ha))
      (fun U hU => hConst U (List.mem_cons_of_mem _ hU))
      (fun f hf => hGen f (List.mem_cons_of_mem _ hf))
    cases a with
    | inl U => exact ⟨⟨trivial, hRest⟩, hConst U hmem _ hOut⟩
    | inr f =>
      refine ⟨⟨hGen f hmem _ hOut, hRest⟩, ?_⟩
      change w.W ((0 : ℝ) • f) (responseWordUnitary w 0 rest v) ∈ P
      rwa [fieldLine_zero w (hvalid _ hmem)]

private theorem responseHistoryLetters_mem (L : ℝ) (d : History) (a : ResponseLetter x)
    (ha : a ∈ responseHistoryLetters x L d) :
    (∃ u ∈ d, a = Sum.inl (x.wait (L * u.2))) ∨
      (∃ u ∈ d, a = Sum.inr (responseKickAmplitude c L u.1)) := by
  let prepr (letters : List (ResponseLetter x)) (u : Label × ℝ) :=
    Sum.inl (x.wait (L * u.2)) :: Sum.inr (responseKickAmplitude c L u.1) :: letters
  suffices h : ∀ letters : List (ResponseLetter x), a ∈ d.foldl prepr letters →
      a ∈ letters ∨ (∃ u ∈ d, a = Sum.inl (x.wait (L * u.2))) ∨
        (∃ u ∈ d, a = Sum.inr (responseKickAmplitude c L u.1)) from
    (h [] ha).resolve_left (by simp)
  clear ha
  intro letters h
  induction d generalizing letters with
  | nil => exact Or.inl h
  | cons u d ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with hPrepr | ⟨j, hj, he⟩ | ⟨j, hj, he⟩
    · simp only [prepr, List.mem_cons] at hPrepr
      rcases hPrepr with he | he | h
      · exact Or.inr (Or.inl ⟨u, List.mem_cons_self, he⟩)
      · exact Or.inr (Or.inr ⟨u, List.mem_cons_self, he⟩)
      · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, List.mem_cons_of_mem _ hj, he⟩)
    · exact Or.inr (Or.inr ⟨j, List.mem_cons_of_mem _ hj, he⟩)

private theorem responseMarkLetters_preserves (w : Field x) (L p : ℝ) (a : History × Label)
    (hProbe : ∀ u ∈ (x.D.energy.power p).domain,
      w.W (responseProbe L (amplitude c.hbar a.2)) u ∈ (x.D.energy.power p).domain)
    {U : Unitary x.H x.H} (hU : Sum.inl U ∈ responseActualMarkLetters w L a) :
    ∀ u ∈ (x.D.energy.power p).domain, U u ∈ (x.D.energy.power p).domain := by
  have hWait (t : ℝ) (u : x.H.E) (hu : u ∈ (x.D.energy.power p).domain) :
      x.wait t u ∈ (x.D.energy.power p).domain :=
    (response_physical_wait_power_graph x t p (show Graph (x.D.energy.power p) u
      ((x.D.energy.power p) ⟨u,hu⟩) from ⟨hu,rfl⟩)).1.choose
  simp only [responseActualMarkLetters, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_cons] at hU
  rcases hU with ⟨j, hj, he⟩ | he | hU
  · rcases responseHistoryLetters_mem L a.1 j hj with ⟨u, _, rfl⟩ | ⟨u, _, rfl⟩
    · cases he
      intro z hz
      rw [physicalWait_symm]
      exact hWait _ _ hz
    · cases he
  · cases he
    exact hProbe
  · rcases responseHistoryLetters_mem L a.1 _ hU with ⟨u, _, he⟩ | ⟨u, _, he⟩
    · cases he
      exact hWait _
    · cases he

private theorem responseMarkLetters_generators (w : Field x) (L p : ℝ) (a : History × Label)
    (hGen : ∀ z ∈ a.1, ∀ u ∈ (x.D.energy.power p).domain,
      u ∈ (w.Φ (responseKickAmplitude c L z.1)).operator.domain ∧
        u ∈ (w.Φ (-responseKickAmplitude c L z.1)).operator.domain)
    {f : Amp} (hf : Sum.inr f ∈ responseActualMarkLetters w L a) :
    ∀ u ∈ (x.D.energy.power p).domain, u ∈ (w.Φ f).operator.domain := by
  simp only [responseActualMarkLetters, List.mem_append, List.mem_map, List.mem_reverse,
    List.mem_cons] at hf
  rcases hf with ⟨j, hj, he⟩ | he | hf
  · rcases responseHistoryLetters_mem L a.1 j hj with ⟨u, _, rfl⟩ | ⟨u, hu, rfl⟩
    · cases he
    · cases he
      exact fun v hv => (hGen u hu v hv).2
  · cases he
  · rcases responseHistoryLetters_mem L a.1 _ hf with ⟨u, _, he⟩ | ⟨u, hu, he⟩
    · cases he
    · cases he
      exact fun v hv => (hGen u hu v hv).1

private theorem responseGraph_initialScaling (w : Field x) (L : ℝ) (v : x.H.E)
    (letters : List (ResponseLetter x)) :
    ResponseWordGraph w v (letters ++ [Sum.inl (x.F.scaling L)]) ↔
      ResponseWordGraph w (x.F.scaling L v) letters := by
  induction letters with
  | nil => simp [ResponseWordGraph]
  | cons a rest ih =>
    have hApply := responseWordUnitary_append w 0 rest [Sum.inl (x.F.scaling L)] v
    change responseWordUnitary w 0 (rest ++ [Sum.inl (x.F.scaling L)]) v =
      responseWordUnitary w 0 rest (x.F.scaling L v) at hApply
    simp only [List.cons_append, ResponseWordGraph, hApply, ih]

/-- A shift preserving the registered power graph at each actual probe and
the true Stone domains for the two signs of each kick give the same-scale
strong slope. Signed waits preserve the graph without any additional input. -/
theorem responseSlope_of_registered_domains (w : Field x) (s : TestsAtMarks)
    {L : ℝ} (hL : 0 < L) (p : ℝ)
    (hScale : ∀ v ∈ (x.F.energy.power (23 / 15)).domain,
      x.F.scaling L v ∈ (x.D.energy.power p).domain)
    (hProbe : ∀ a ∈ s, ∀ u ∈ (x.D.energy.power p).domain,
      w.W (responseProbe L (amplitude c.hbar a.2)) u ∈ (x.D.energy.power p).domain)
    (hGen : ∀ a ∈ s, ∀ z ∈ a.1, ∀ u ∈ (x.D.energy.power p).domain,
      u ∈ (w.Φ (L • dilate L (amplitude c.hbar z.1))).operator.domain ∧
        u ∈ (w.Φ (-(L • dilate L (amplitude c.hbar z.1)))).operator.domain) :
    SlopeAt w s L (fun v => deriv (fun b => quantumResponse w s L b v) 0) := by
  apply responseSlope_of_wordGraphs w hL s
  intro v hv
  refine ⟨trivial, (responseGraph_initialScaling w L v _).mpr ?_⟩
  apply (responseWordGraph_of_preserves w _ _ (x.D.energy.power p).domain (hScale v hv) ?_ ?_ ?_).1
  · intro a ha
    exact responseExperimentLetters_valid w hL s a
      (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
  · intro U hU
    obtain ⟨a, ha, hU⟩ := List.mem_flatMap.mp hU
    exact responseMarkLetters_preserves w L p a (hProbe a ha) hU
  · intro f hf
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.mp hf
    exact responseMarkLetters_generators w L p a (hGen a ha) hf

/-- A strict gap between the registered exponent and the incident slope
order absorbs the stated small loss through the installed energy map.
The bound is uniform in the dilation for L ≥ 1. -/
theorem response_scaled_registered_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hMap : SmallGraphLoss x.F.energy x.energyMap) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p < 23 / 15) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ v z : x.H.E,
      Graph (x.F.energy.power (23 / 15)) v z →
      x.D.energy.graphBound p (x.F.scaling L v) (C * ‖z‖) := by
  obtain ⟨C, hC, hControl⟩ := hMap p hp (23 / 15 - p) (sub_pos.mpr hp')
  have hEq : p + (23 / 15 - p) = 23 / 15 := by ring
  rw [hEq] at hControl
  refine ⟨C, hC, fun {L} hL v z hz => ?_⟩
  have hPos := zero_lt_one.trans_le hL
  have hScale : x.F.energy.graphBound (23 / 15) (x.F.scaling L v) ‖z‖ := by
    rw [hF] at hz ⊢
    change (S.fock c.hbar).energy.graphBound (23 / 15) (S.scaling L v) ‖z‖
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using
      sharpReturn_scaling_power c S hPos (by norm_num : 0 ≤ (23 / 15 : ℝ)) hz
  obtain ⟨y, hy, hny⟩ := hScale
  obtain ⟨d, hd, hnd⟩ := hControl _ _ hy
  refine ⟨x.energyMap.symm d, ?_, ?_⟩
  · apply (transportPower (sharpReturn_energy_transport x) p _ _).mpr
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hd
  · rw [x.energyMap.symm.norm_map]
    exact hnd.trans (mul_le_mul_of_nonneg_left hny hC)

end QG.Scalar.Fields
