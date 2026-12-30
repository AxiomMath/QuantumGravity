import QG.Scalar.Dynamics.Einstein.Fluctuations.ExtractedRms
import QG.Scalar.Dynamics.Einstein.Fluctuations.OrderedMoments
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCharacteristic
import QG.Scalar.Dynamics.Einstein.Readings

/-! The three simultaneous marked word tests on the registered cut.
The macroscopic comparison uses only the field RMS of each letter. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Witness Boson Fields QG.Approximation
open private macroUnitary macroUnitary_op from QG.Scalar.Fields.Reconstruction.ReadingTransfer

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {T : History → Tangent} {S : Sectors x.H} {A : Shear c} {B : WhiteBasis}
  {U : Set History}

/-- The threshold is common to the exact macroscopic product, Gaussian
characteristic, and the two evaluated lists in the ordered moment. -/
theorem words_of_extracted (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (hU : Canonical.GoodFamily e U)
    {K : ℝ} (hK : 1 ≤ K)
    (hBound : ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((T h).inverse f) ≤ K * normAmp f)
    (ht : ExtractedTransport w e S T U) (F : List Amp) (hf : ∀ f ∈ F, Probe c f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) → Canonical.WordsAt w e T L ε (h.zip F) := by
  have hi := cutInsertions w hx hF
  have hChar := uniform_characteristic_of_extracted hx hF hJ hK hBound hi ht F hf ε hε
  have hOrd := uniform_ordered_moments_of_extracted hx hF hJ hK hBound hi ht F hf ε hε
  let δ := ε / (1 + (F.length : ℝ))
  have hden : 0 < 1 + (F.length : ℝ) := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hFreq : ∀ᶠ L in atTop, ∀ f ∈ F, ∀ d ∈ U, MarkedFieldRms w e L δ d f :=
    (List.finite_toSet F).eventually_all.mpr fun f h =>
      field_rms_of_extracted hx hF hJ hU ht (hf f h) δ hδ
  filter_upwards [hFreq,hChar,hOrd,eventually_gt_atTop (0 : ℝ)] with L hr hc ho hpos
  intro d hd h hlen hh
  refine ⟨?_,hc d hd h hlen hh,ho d hd h hlen hh⟩
  let s := h.zip F
  let W (a : History × Amp) := macroUnitary w L a.1 a.2
  let p (a : History × Amp) := ell c a.2 (Canonical.follow e a.1)
  have hBound (a : History × Amp) (ha : a ∈ s) : ‖W a x.o - cis (p a) • x.o‖ ≤ δ := by
    obtain ⟨ha₁,ha₂⟩ := List.of_mem_zip (show a ∈ h.zip F from ha)
    exact (macroscopic_of_rms w hpos a.1 (hf a.2 ha₂).1
      (hr a.2 ha₂ d hd a.1 (hh a.1 ha₁))).le
  have hLen : s.length = F.length := by simp [s,List.length_zip,hlen]
  have hSum : (s.map fun a => ‖W a x.o - cis (p a) • x.o‖).sum < ε := by
    calc
      _ ≤ (s.map fun _ => δ).sum := List.sum_le_sum hBound
      _ = (F.length : ℝ) * δ := by simp [List.sum_replicate, nsmul_eq_mul,hLen]
      _ < (1 + (F.length : ℝ)) * δ := by linarith only [hδ]
      _ = ε := mul_div_cancel₀ _ hden.ne'
  simpa only [Function.comp_def,W,macroUnitary_op,p] using
    (ordered_phase_error s W p x.o).trans_lt hSum

theorem words_of_transport (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hJ : x.J x.o = x.o) (hU : Canonical.GoodFamily e U)
    {K : ℝ} (hK : 1 ≤ K)
    (hBound : ∀ d ∈ U, ∀ h, Mark d h → ∀ f, Amplitude f →
      normAmp ((T h).inverse f) ≤ K * normAmp f)
    (ht : FamilyTransport w e S T U) (F : List Amp) (hf : ∀ f ∈ F, Probe c f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = F.length →
      (∀ a ∈ h, Mark d a) → Canonical.WordsAt w e T L ε (h.zip F) :=
  words_of_extracted hx hF hJ hU hK hBound ht.extract F hf ε hε

variable {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "W" => D.field F p o
local notation "E" => D.background F p o

theorem registeredWordsOfExtracted (hU : Canonical.GoodFamily E U)
    (ht : ExtractedTransport W E completedSectors D.S U)
    (f : List Amp) (hf : ∀ a ∈ f, Probe c a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = f.length →
      (∀ a ∈ h, Mark d a) → Canonical.WordsAt W E D.S L ε (h.zip f) := by
  obtain ⟨K,hK,h⟩ := registeredMarkedInverseBound D F p o hU
  exact words_of_extracted (A := lateShear c) (B := whiteBasis)
    rfl rfl F.finalLaws.field.1 hU hK h ht f hf ε hε

theorem registeredWords (hU : Canonical.GoodFamily E U)
    (ht : FamilyTransport W E completedSectors D.S U)
    (f : List Amp) (hf : ∀ a ∈ f, Probe c a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ d ∈ U, ∀ h : List History, h.length = f.length →
      (∀ a ∈ h, Mark d a) → Canonical.WordsAt W E D.S L ε (h.zip f) :=
  registeredWordsOfExtracted D F p o hU ht.extract f hf ε hε

/-- Both reading assertions and the causal response precede the
Hamiltonian and free-oscillator RMS tests. -/
theorem readings_of_transport
    (ht : ∀ U, Canonical.GoodFamily E U → FamilyTransport W E completedSectors D.S U) :
    (∀ b, Canonical.Reconstruction W E b ∧ Canonical.StressTest W E b) ∧
      Canonical.CausalPhase W E := by
  refine ⟨D.readings F p o fun U hU _ hf =>
    field_rms_of_transport (x := D.final F p o) (w := W) (e := E) (T := D.S)
      (S := completedSectors) (A := lateShear c) (B := whiteBasis)
      rfl rfl F.finalLaws.field.1 hU (ht U hU) hf,
    D.causal W E rfl rfl le_rfl le_rfl le_rfl D.linearizes ?_ D.finite⟩
  intro d hd q hq
  have hU : Canonical.GoodFamily E {d} := Or.inr ⟨d,hd,rfl⟩
  let marks := q.map Prod.fst
  let probes := q.map Prod.snd
  have hz : q = marks.zip probes := List.zip_of_prod rfl rfl
  have hf : ∀ f ∈ probes, Probe c f := by
    intro f h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (hq a ha).2
  have hm : ∀ h ∈ marks, Mark d h := by
    intro h hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact (hq a ha).1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [registeredWords D F p o hU (ht _ hU) probes hf ε hε] with L hL
  have h := hL d (Set.mem_singleton d) marks (by simp [marks,probes]) hm
  rw [← hz] at h
  rw [dist_eq_norm]
  exact h.2.1

end QG.Scalar.Dynamics.Einstein
