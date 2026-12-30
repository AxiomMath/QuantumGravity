import QG.Scalar.Dynamics.Einstein.Fluctuations.ExtractedTransport
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

/-! A finite word admits a common subsequence for its marked transports.
This yields eventual uniformity for tests on the marked zip. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson

open private jointColumn_extend jointColumn_map_subseq
  from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

set_option autoImplicit false

theorem JointTransport.subseq {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {U V : ℕ → Unitary H H} (h : JointTransport E L U V) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    JointTransport E (L ∘ φ) (U ∘ φ) (V ∘ φ) := by
  refine ⟨jointColumn_map_subseq hL hφ h.forward, jointColumn_map_subseq hL hφ h.backward,
    jointColumn_map_subseq hL hφ h.leading, jointColumn_map_subseq hL hφ h.reverse, ?_⟩
  intro v hv
  have hClose := (h.close _ (jointColumn_extend hL hφ hv)).comp hφ.tendsto_atTop
  simpa only [Function.comp_def, hφ.injective.extend_apply] using hClose

variable {c : Constants} {x : Realized c}

theorem MarkTransport.subseq {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {T : History → Tangent} {L : ℕ → ℝ} {h : ℕ → History}
    (ht : MarkTransport w e S T L h) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    MarkTransport w e S T (L ∘ φ) (h ∘ φ) := by
  obtain ⟨y, V, hy, hFollow, hAmp, hJoint, hProbe⟩ := ht
  refine ⟨y ∘ φ, V ∘ φ, fun n => hy (φ n), hFollow.comp hφ.tendsto_atTop,
    fun n => hAmp (φ n), hJoint.subseq hφ hL, ?_⟩
  intro f hf
  obtain ⟨g, hg, hInverse, hIntertwine⟩ := hProbe f hf
  exact ⟨g ∘ φ, fun n => hg (φ n), hInverse.comp hφ.tendsto_atTop,
    fun n => hIntertwine (φ n)⟩

theorem ExtractedTransport.word {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {T : History → Tangent} {U : Set History}
    (ht : ExtractedTransport w e S T U) (F : List Amp)
    (L : ℕ → ℝ) (d : ℕ → History) (h : ℕ → List History)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hd : ∀ n, d n ∈ U)
    (hLength : ∀ n, (h n).length = F.length)
    (hMarks : ∀ n a, a ∈ h n → Mark (d n) a) :
    ∃ φ, StrictMono φ ∧ WordTransport w e S T (L ∘ φ) F (h ∘ φ) := by
  induction F generalizing L d h with
  | nil =>
    exact ⟨id, strictMono_id, trivial⟩
  | cons f F ih =>
    have hHead (n : ℕ) : Mark (d n) ((h n).headD []) := by
      apply hMarks n
      have hn := hLength n
      cases hList : h n with
      | nil => simp [hList] at hn
      | cons a as => simp
    obtain ⟨φ, hφ, hFirst⟩ := ht L d (fun n => (h n).headD []) hL hp hd hHead
    have hTailLength (n : ℕ) : ((h (φ n)).tail).length = F.length := by
      simp [List.length_tail, hLength (φ n)]
    have hTailMarks (n : ℕ) (a : History) (ha : a ∈ (h (φ n)).tail) :
        Mark ((d ∘ φ) n) a :=
      hMarks (φ n) a (List.mem_of_mem_tail ha)
    obtain ⟨ψ, hψ, hTail⟩ := ih (L ∘ φ) (d ∘ φ) (fun n => (h (φ n)).tail)
      (hL.comp hφ.tendsto_atTop) (fun n => hp (φ n)) (fun n => hd (φ n))
      hTailLength hTailMarks
    have hNonneg : ∀ᶠ n in atTop, 0 ≤ (L ∘ φ) n :=
      Filter.Eventually.of_forall fun n => (hp (φ n)).le
    exact ⟨φ ∘ ψ, hφ.comp hψ, hFirst.subseq hψ hNonneg, hTail⟩

theorem ExtractedTransport.eventually_zip {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {T : History → Tangent} {U : Set History}
    (ht : ExtractedTransport w e S T U) (F : List Amp)
    (P : ℝ → List (History × Amp) → Prop)
    (hs : ∀ (L : ℕ → ℝ) (d : ℕ → History) (h : ℕ → List History),
      Tendsto L atTop atTop → (∀ n, 0 < L n) → (∀ n, d n ∈ U) →
      (∀ n, (h n).length = F.length) → (∀ n a, a ∈ h n → Mark (d n) a) →
      WordTransport w e S T L F h → ∀ᶠ n in atTop, P (L n) ((h n).zip F)) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) → P L (h.zip F) := by
  refine (eventually_marked_extract (U := U)
    (fun d (h : List History) => h.length = F.length ∧ ∀ a ∈ h, Mark d a) (fun L h => P L (h.zip F)) ?_).mono ?_
  · intro L d h hL hp hd hm
    obtain ⟨φ,hφ,hWord⟩ := ht.word F L d h hL hp hd (fun n => (hm n).1) (fun n => (hm n).2)
    exact ⟨φ,hφ,hs (L ∘ φ) (d ∘ φ) (h ∘ φ) (hL.comp hφ.tendsto_atTop)
      (fun n => hp (φ n)) (fun n => hd (φ n)) (fun n => (hm (φ n)).1)
      (fun n => (hm (φ n)).2) hWord⟩
  · exact fun _ H d hd h hLength hMarks => H d hd h ⟨hLength,hMarks⟩

end QG.Scalar.Dynamics.Einstein
