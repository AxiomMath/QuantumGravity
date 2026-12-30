import QG.Scalar.Dynamics.Einstein.Fluctuations.ExtractedWord
import QG.Scalar.Dynamics.Einstein.Fluctuations.MeasuredInsertion

/-! Ordered centred fields at arbitrary signed marks.

Evaluate the two suffixes from the right. The free suffix has bounded
norm on a fixed occupation interval. The physical suffix has a joint
graph bound and agrees on all bounded tests in every such interval.
At the end only the vacuum test is required. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Scattering
open Geometry.DifferenceProof (mapValid)
open private evaluates_append_field from QG.Scalar.Fields.Operators.MarkedInstantaneous

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {w : Field x} {S : Sectors x.H}
  {T : History → Tangent} {A : Shear c} {B : WhiteBasis}
  (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o)
  {U : Set History} {C : ℝ} (hC : 1 ≤ C)
  (hBound : ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
    normAmp ((T h).inverse f) ≤ C * normAmp f)
  (hInsert : CutInsertions w S) {e : Canonical.Background x}

include hx hF hJ hC hBound hInsert

private theorem ordered_columns (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hp : ∀ n, 0 < L n) (d : ℕ → History) (hd : ∀ n, d n ∈ U)
    (F : List Amp) (hf : ∀ f ∈ F, Probe c f) (h : ℕ → List History)
    (hlen : ∀ n, (h n).length = F.length)
    (hmark : ∀ n a, a ∈ h n → Mark (d n) a) (hWord : WordTransport w e S T L F h) :
    ∃ v u : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L v ∧ BoundedColumn u ∧
      (∀ n, u n ∈ orderedLow S (2*F.length)) ∧ OccupationTests S v u ∧
      (∀ᶠ n in atTop, Targets.Evaluates (((h n).zip F).flatMap (centered w (L n)))
        x.o (cutEntry x (L n) (v n))) ∧
      (∀ n, Targets.Evaluates (((h n).zip F).map fun a =>
        (w.freeΦ ((T a.1).inverse a.2)).operator) x.o (u n)) := by
  induction F generalizing h with
  | nil =>
    have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
    refine ⟨fun _ => x.o, fun _ => x.o, ?_, ⟨1, zero_le_one, Eventually.of_forall fun _ =>
      (vacuum_norm x).le⟩, fun _ => ?_, ?_, Eventually.of_forall fun n => ?_, fun n => ?_⟩
    · rw [ho]
      exact JointColumn.vacuum S c.hbar hL
    · rw [ho]
      exact orderedLow_vac S
    · intro N t _ _
      simp
    · rw [cutEntry_vacuum hJ (hp n)]
      simp only [List.zip_nil_right, List.flatMap_nil]
      rfl
    · simp only [List.zip_nil_right, List.map_nil]
      rfl
  | cons f F ih =>
    rw [WordTransport] at hWord
    let a (n : ℕ) := (h n).headD []
    let k (n : ℕ) := (h n).tail
    have hsplit (n : ℕ) : h n = a n :: k n := by
      cases hh : h n with
      | nil => have he := hlen n; simp [hh] at he
      | cons b l => simp [a, k, hh]
    have hk (n : ℕ) : (k n).length = F.length := by
      have he := hlen n
      rw [hsplit n] at he
      exact Nat.succ.inj he
    have ha (n : ℕ) : Mark (d n) (a n) :=
      hmark n _ (by rw [hsplit n]; exact List.mem_cons_self)
    obtain ⟨v, u, hv, hu, huLow, hvu, hPhy, hOrd⟩ :=
      ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) k hk
        (fun n g hg => hmark n g (by rw [hsplit n]; exact List.mem_cons_of_mem _ hg)) hWord.2
    have hProbe := hf f List.mem_cons_self
    obtain ⟨R, _⟩ := hWord.1.read hProbe
    have hM : 0 ≤ C * normAmp f := mul_nonneg (zero_le_one.trans hC) (Real.sqrt_nonneg _)
    have hB (n : ℕ) := hBound (d n) (hd n) (a n) (ha n) f hProbe.1
    obtain ⟨z, hz, hzLow, hzB⟩ := ordinaryTestColumn w S hF huLow hu
      (fun n => mapValid (T (a n)).continuous.2 hProbe.1) hM (Eventually.of_forall hB)
    obtain ⟨y, hy, hyz, hLetter⟩ := R.measured hx hF hJ hp hL hProbe (hInsert L hL hp f hProbe)
      hM hB hv hu hvu hz
    refine ⟨y, z, hy, hzB, ?_, hyz, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.mul_succ] using hzLow
    · filter_upwards [hPhy, hLetter] with n hn hn'
      rw [hsplit n, List.zip_cons_cons, List.flatMap_cons]
      exact evaluates_append_field _ _ hn hn'
    · intro n
      rw [hsplit n, List.zip_cons_cons, List.map_cons]
      obtain ⟨hdom, hval⟩ := hz n
      exact ⟨⟨u n, hdom⟩, hOrd n, hval⟩

/-- The last conjunct of WordsAt with one threshold for all marked
placements of any fixed finite ordered list of canonical probes. -/
theorem uniform_ordered_moments_of_extracted (ht : ExtractedTransport w e S T U)
    (F : List Amp) (hf : ∀ f ∈ F, Probe c f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) →
      let s := h.zip F
      let g := s.map fun a => (T a.1).inverse a.2
      ∃ u v, Targets.Evaluates (s.flatMap (centered w L)) x.o u ∧
        Targets.Evaluates (g.map fun f => (w.freeΦ f).operator) x.o v ∧
        ‖⟪x.o, u⟫_ℂ - ⟪x.o, v⟫_ℂ‖ < ε := by
  refine ht.eventually_zip F (fun L s => ∃ u v,
    Targets.Evaluates (s.flatMap (centered w L)) x.o u ∧
    Targets.Evaluates ((s.map fun a => (T a.1).inverse a.2).map
      fun f => (w.freeΦ f).operator) x.o v ∧ ‖⟪x.o, u⟫_ℂ - ⟪x.o, v⟫_ℂ‖ < ε) ?_
  intro L d h hL hp hd hlen hmark hWord
  obtain ⟨v, u, _, _, _, hvu, hPhy, hOrd⟩ := ordered_columns hx hF hJ hC hBound hInsert
    L hL hp d hd F hf h hlen hmark hWord
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have htest := hvu 0 (fun _ => x.o) (fun _ => ho.symm ▸ orderedLow_vac S)
    ⟨1, zero_le_one, Eventually.of_forall fun _ => (vacuum_norm x).le⟩
  filter_upwards [hPhy, htest.norm.eventually_lt_const (by simpa using hε : ‖(0:ℂ)‖ < ε)]
    with n hn hsmall
  refine ⟨_, u n, hn, ?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def] using hOrd n
  · rw [← cutEntry_vacuum hJ (hp n), LinearIsometryEquiv.inner_map_map,
      cutEntry_vacuum hJ (hp n), ← inner_sub_right]
    exact hsmall

/-- Uniform marked ordered moments from transport on the entire sequence. -/
theorem uniform_ordered_moments (ht : FamilyTransport w e S T U)
    (F : List Amp) (hf : ∀ f ∈ F, Probe c f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) →
      let s := h.zip F
      let g := s.map fun a => (T a.1).inverse a.2
      ∃ u v, Targets.Evaluates (s.flatMap (centered w L)) x.o u ∧
        Targets.Evaluates (g.map fun f => (w.freeΦ f).operator) x.o v ∧
        ‖⟪x.o, u⟫_ℂ - ⟪x.o, v⟫_ℂ‖ < ε :=
  uniform_ordered_moments_of_extracted hx hF hJ hC hBound hInsert ht.extract F hf ε hε

end QG.Scalar.Dynamics.Einstein
