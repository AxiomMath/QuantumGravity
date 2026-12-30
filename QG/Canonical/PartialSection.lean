import QG.ScalarModel.PassiveChanges
import QG.Canonical.Evolution
import QG.Boson.AmpSpace
import QG.Boson.Labels
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Partial reduced-data charts at regular solutions and marked requests. Transport the
physical experiment at one marked solution in a fixed end frame (Volumes I and V). -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Canonical.Section

open QG.ScalarModel

abbrev Differential := Label ≃L[ℝ] Label

def Directional (F : Label → Label) (z w v : Label) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (F (z + t • w) - F z)) (𝓝[≠] 0) (𝓝 v)

structure Regularity (chart : OpenPartialHomeomorph Label Label)
    (tangent : Label → Differential) : Prop where
  smooth : Transport.smoothSection chart.source chart
  smoothInv : Transport.smoothSection chart.target chart.symm
  variation : ∀ z ∈ chart.source, ∀ w, Directional chart z w (tangent z w)
  variationInv : ∀ y ∈ chart.target, ∀ w,
    Directional chart.symm y w ((tangent (chart.symm y)).symm w)

structure Change where
  chart : OpenPartialHomeomorph Label Label
  tangent : Label → Differential
  regular : Regularity chart tangent
  symplectic : ∀ z ∈ chart.source, ∀ u v, sigma (tangent z u) (tangent z v) = sigma u v

namespace Change

def symm (A : Change) : Change where
  chart := A.chart.symm
  tangent := fun y => (A.tangent (A.chart.symm y)).symm
  regular :=
    { smooth := A.regular.smoothInv
      smoothInv := A.regular.smooth
      variation := A.regular.variationInv
      variationInv := by
        intro z hz w
        simpa only [OpenPartialHomeomorph.symm_symm, A.chart.left_inv hz,
          ContinuousLinearEquiv.symm_symm] using A.regular.variation z hz w }
  symplectic := by
    intro y hy u v
    have h := A.symplectic (A.chart.symm y) (A.chart.map_target hy)
      ((A.tangent (A.chart.symm y)).symm u) ((A.tangent (A.chart.symm y)).symm v)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

theorem symm_tangent_at (A : Change) {z : Label} (hz : z ∈ A.chart.source) :
    A.symm.tangent (A.chart z) = (A.tangent z).symm := by
  exact congrArg (fun z => (A.tangent z).symm) (A.chart.left_inv hz)

theorem symm_tangent_apply (A : Change) {z : Label} (hz : z ∈ A.chart.source) (v : Label) :
    A.symm.tangent (A.chart z) (A.tangent z v) = v := by
  rw [A.symm_tangent_at hz, ContinuousLinearEquiv.symm_apply_apply]

def compositeTangent (A B : Change) (z : Label) : Differential :=
  (A.tangent z).trans (B.tangent (A.chart z))

theorem composite_source (A B : Change) :
    (A.chart.trans B.chart).source = A.chart.source ∩ A.chart ⁻¹' B.chart.source :=
  A.chart.trans_source B.chart

theorem composite_target (A B : Change) :
    (A.chart.trans B.chart).target = B.chart.target ∩ B.chart.symm ⁻¹' A.chart.target :=
  A.chart.trans_target B.chart

/-- The straight-line and finite-plane tests of the actual composite. -/
abbrev CompData (A B : Change) : Prop :=
  Regularity (A.chart.trans B.chart) (A.compositeTangent B)

def trans (A B : Change) (h : A.CompData B) : Change where
  chart := A.chart.trans B.chart
  tangent := A.compositeTangent B
  regular := h
  symplectic := by
    intro z hz u v
    rw [A.composite_source B] at hz
    change sigma (B.tangent (A.chart z) (A.tangent z u))
      (B.tangent (A.chart z) (A.tangent z v)) = sigma u v
    rw [B.symplectic (A.chart z) hz.2, A.symplectic z hz.1]

def Matches (A B C : Change) : Prop :=
  ∀ z ∈ (A.chart.trans B.chart).source, z ∈ C.chart.source ∧
    C.chart z = B.chart (A.chart z) ∧ C.tangent z = A.compositeTangent B z

theorem trans_matches (A B : Change) (h : A.CompData B) : A.Matches B (A.trans B h) :=
  fun _ hz => ⟨hz, rfl, rfl⟩

theorem inverse_at_triple {A B C : Change} (h : A.Matches B C)
    {z : Label} (hz : z ∈ (A.chart.trans B.chart).source) (v : Label) :
    (C.tangent z).symm v = (A.tangent z).symm ((B.tangent (A.chart z)).symm v) := by
  rw [(h z hz).2.2]
  rfl

theorem inverse_point_at_triple {A B C : Change} (h : A.Matches B C)
    {z : Label} (hz : z ∈ (A.chart.trans B.chart).source) :
    B.chart.symm (C.chart z) = A.chart z ∧ C.chart.symm (B.chart (A.chart z)) = z := by
  obtain ⟨hzC, hpoint, _⟩ := h z hz
  rw [A.composite_source B] at hz
  exact ⟨hpoint ▸ B.chart.left_inv hz.2, hpoint ▸ C.chart.left_inv hzC⟩

end Change

/-- A partial presentation of a transition already fixed by the prescription. -/
structure Change.Presents (A : Change) (B : SectionChange) : Prop where
  source : A.chart.source = B.source
  target : A.chart.target = B.target
  point : Set.EqOn A.chart B.chart B.source
  tangent : Set.EqOn A.tangent B.tangent B.source

theorem Change.matches_of_second {A B C : Change} {a b c : SectionChange}
    (ha : A.Presents a) (hb : B.Presents b) (hc : C.Presents c)
    (h : Transport.second a b c) : A.Matches B C := by
  intro z hz
  rw [A.composite_source B] at hz
  have hza : z ∈ a.source := ha.source ▸ hz.1
  have hab := ha.point hza
  have hzb : a.chart z ∈ b.source := hab ▸ (hb.source ▸ hz.2)
  obtain ⟨hzc, hp, ht⟩ := h z hza hzb
  refine ⟨hc.source ▸ hzc, ?_, ?_⟩
  · rw [hc.point hzc, hab, hb.point hzb, hp]
  · apply ContinuousLinearEquiv.ext
    funext v
    change C.tangent z v = B.tangent (A.chart z) (A.tangent z v)
    rw [hc.tangent hzc, hab, hb.tangent hzb, ha.tangent hza, ht]

variable {H : Hilbert}

def Change.writeRequest (A : Change) (r : Request H) : Request H :=
  { r with background := A.chart r.background }

def Change.readRequest (A : Change) (r : Request H) : Request H :=
  { r with background := A.chart.symm r.background }

theorem Change.read_written (A : Change) (r : Request H) (hr : r.background ∈ A.chart.source) :
    A.readRequest (A.writeRequest r) = r := by
  unfold readRequest writeRequest
  rw [A.chart.left_inv hr]

theorem Change.requests_at_triple {A B C : Change} (h : A.Matches B C) (r : Request H)
    (hr : r.background ∈ (A.chart.trans B.chart).source) :
    B.writeRequest (A.writeRequest r) = C.writeRequest r := by
  unfold writeRequest
  rw [(h _ hr).2.1]

section Actual

variable {c : Constants} {x : Realized c}

/-- The conditional stock is tied to the instrument returned by the actual realization. -/
structure ConditionalOutput (x : Realized c) (r : Request x.H) where
  instrument : Instrument x.H r.port (ℕ × (ℕ → ℝ)) r.outcome
  installed : x.Q.operation r = some instrument
  event : Set r.outcome
  measurable : MeasurableSet event
  stock : Density r.port.E
  conditional : (instrument.event r.history event).conditionalState r.stock stock

theorem operation_congr {r' r : Request x.H} (hr : r' = r) :
    HEq (x.Q.operation r') (x.Q.operation r) := by
  cases hr
  rfl

open QG.Boson

private theorem boundedReal_congr {F : Amp → Amp} (hF : BoundedReal F)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (hfg : f =ᵐ[volume] g) :
    F f =ᵐ[volume] F g := by
  obtain ⟨K, hK⟩ := hF
  let u : Amp := (-1 : ℝ) • g + f
  have hu : Amplitude u := by
    simpa only [u, neg_one_smul, neg_add_eq_sub] using amplitude_sub hf hg
  have hu0 : u =ᵐ[volume] (0 : Amp) := by
    filter_upwards [hfg] with k hk
    simp only [u, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_one_smul, hk, neg_add_cancel]
  have hnorm : normAmp u = 0 := by
    rw [← ampLp_norm hu, ampLp_congr hu zero_amplitude hu0, ampLp_zero, norm_zero]
  have hFu := (hK u hu).1
  have hFuLp : ampLp (F u) = 0 := by
    apply norm_eq_zero.mp
    rw [ampLp_norm hFu]
    exact le_antisymm (by simpa only [hnorm, mul_zero] using (hK u hu).2.1) (Real.sqrt_nonneg _)
  have hFu0 : F u =ᵐ[volume] (0 : Amp) := by
    have hr := frameRep_ampLp hFu
    have hr0 := frameRep_ampLp zero_amplitude
    rw [hFuLp] at hr
    rw [ampLp_zero] at hr0
    exact hr.symm.trans hr0
  filter_upwards [(hK g hg).2.2 f hf (-1), hFu0] with k hk hk0
  apply sub_eq_zero.mp
  simpa only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_one_smul, neg_add_eq_sub] using
    hk.symm.trans hk0

private theorem l2Limit_representative {ι : Type} {l : Filter ι} {a : ι → Amp} {f g : Amp}
    (h : L2Limit l a f) (hg : Amplitude g) (hfg : f =ᵐ[volume] g) : L2Limit l a g := by
  refine ⟨hg, h.2.1, h.2.2.congr' ?_⟩
  filter_upwards [h.2.1] with i hi
  rw [← ampLp_norm (amplitude_sub hi h.1), ← ampLp_norm (amplitude_sub hi hg),
    ampLp_sub hi h.1, ampLp_sub hi hg, ampLp_congr h.1 hg hfg]

/-- A relation on the chart tangent labels, read in the original amplitude coordinates. -/
def directIn (c : Constants) (P : Tangent) (A B : Change) (z y u v : Label) : Prop :=
  P.direct (amplitude c.hbar ((A.tangent z).symm u)) =ᵐ[volume]
    amplitude c.hbar ((B.tangent y).symm v)

def inverseIn (c : Constants) (P : Tangent) (A B : Change) (z y u v : Label) : Prop :=
  P.inverse (amplitude c.hbar ((B.tangent y).symm v)) =ᵐ[volume]
    amplitude c.hbar ((A.tangent z).symm u)

theorem inverseIn_of_directIn (A B : Change) (P : Tangent) {z y u v : Label}
    (h : directIn c P A B z y u v) : inverseIn c P A B z y u v := by
  have hf := amplitude_valid c.quantum ((A.tangent z).symm u)
  have hg := amplitude_valid c.quantum ((B.tangent y).symm v)
  obtain ⟨_, hd⟩ := P.continuous.1
  exact (boundedReal_congr P.continuous.2 (hd _ hf).1 hg h).symm.trans (P.onto _ hf).2

theorem directIn_of_inverseIn (A B : Change) (P : Tangent) {z y u v : Label}
    (h : inverseIn c P A B z y u v) : directIn c P A B z y u v := by
  have hf := amplitude_valid c.quantum ((A.tangent z).symm u)
  have hg := amplitude_valid c.quantum ((B.tangent y).symm v)
  obtain ⟨_, hi⟩ := P.continuous.2
  exact (boundedReal_congr P.continuous.1 (hi _ hg).1 hf h).symm.trans (P.onto _ hg).1

variable (e : Background x)

structure SolutionCharts (h : History) where
  input : Change
  output : Change
  endpoint : Label
  input_mem : (0 : Label) ∈ input.chart.source
  output_mem : endpoint ∈ output.chart.source
  endpoint_rep : energyData c endpoint =ᵐ[volume] follow e h

/-- The physical secant for a direction supplied in the new input chart. -/
def inputSecant {h : History} (C : SolutionCharts e h) (u : Label) (t : ℝ) : Amp :=
  toAmp c (t⁻¹ • (follow e h (t • energyData c ((C.input.tangent 0).symm u)) - follow e h))

theorem represented_variation {h : History} (C : SolutionCharts e h) (S : History → Tangent)
    (hreg : Regular e h) (hlin : Linearizes e S) {f g : Label}
    (hrep : (S h).direct (amplitude c.hbar f) =ᵐ[volume] amplitude c.hbar g) :
    let u := C.input.tangent 0 f
    let v := C.output.tangent C.endpoint g
    Directional C.input.chart 0 f u ∧ Directional C.output.chart C.endpoint g v ∧
      TangentRestarts e h f ∧ L2Limit (𝓝[≠] (0 : ℝ)) (inputSecant e C u) (amplitude c.hbar g) ∧
      directIn c (S h) C.input C.output 0 C.endpoint u v ∧
      inverseIn c (S h) C.input C.output 0 C.endpoint u v := by
  obtain ⟨hr, hl⟩ := hlin h hreg f
  have hd : directIn c (S h) C.input C.output 0 C.endpoint
      (C.input.tangent 0 f) (C.output.tangent C.endpoint g) := by
    simpa only [directIn, ContinuousLinearEquiv.symm_apply_apply] using hrep
  have hsec : inputSecant e C (C.input.tangent 0 f) = fun t : ℝ =>
      toAmp c (t⁻¹ • (follow e h (t • energyData c f) - follow e h)) := by
    funext t
    unfold inputSecant
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hl' : L2Limit (𝓝[≠] (0 : ℝ)) (inputSecant e C (C.input.tangent 0 f))
      (amplitude c.hbar g) := by
    rw [hsec]
    exact l2Limit_representative hl (amplitude_valid c.quantum g) hrep
  exact ⟨C.input.regular.variation 0 C.input_mem f,
    C.output.regular.variation C.endpoint C.output_mem g, hr, hl', hd,
    inverseIn_of_directIn C.input C.output (S h) hd⟩

theorem represented_pairing {h : History} (C : SolutionCharts e h) (S : History → Tangent)
    {f f' g g' : Label}
    (hg : (S h).direct (amplitude c.hbar f) =ᵐ[volume] amplitude c.hbar g)
    (hg' : (S h).direct (amplitude c.hbar f') =ᵐ[volume] amplitude c.hbar g') :
    sigma (C.output.tangent C.endpoint g) (C.output.tangent C.endpoint g') =
      sigma (C.input.tangent 0 f) (C.input.tangent 0 f') := by
  have hp : pairAmp ((S h).direct (amplitude c.hbar f)) ((S h).direct (amplitude c.hbar f')) =
      pairAmp (amplitude c.hbar g) (amplitude c.hbar g') := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [hg, hg'] with k hk hk'
    rw [hk, hk']
  rw [C.output.symplectic _ C.output_mem, C.input.symplectic _ C.input_mem,
    amplitude_sigma c.quantum, amplitude_sigma c.quantum, ← hp,
    (S h).symplectic _ _ (amplitude_valid c.quantum f) (amplitude_valid c.quantum f')]

/-- The request is located at the reached classical solution, including marks
inside a wait and the two faces of a kick. Admission of the next operation is
determined by the prescription and can depend on the recorded history. -/
structure AtMark (d h : History) (r : Request x.H) : Prop where
  mark : Mark d h
  regular : Regular e h
  background : energyData c r.background =ᵐ[volume] follow e h
  inside : inBall e.radius (follow e h)

/-- Read the generator and momentum of the actual reduced data in placed
coordinates, using the same reduced energy as the marked development. -/
def chargeIn (A : Change) (y : Label) : Four :=
  let z := energyData c (A.chart.symm y)
  (e.E z, flux z)

theorem charge_at (A : Change) {z : Label} (hz : z ∈ A.chart.source) :
    chargeIn e A (A.chart z) = (e.E (energyData c z), flux (energyData c z)) := by
  unfold chargeIn
  rw [A.chart.left_inv hz]

theorem AtMark.charge {d h : History} {r : Request x.H} (p : AtMark e d h r)
    (A : Change) (hr : r.background ∈ A.chart.source) :
    chargeIn e A (A.writeRequest r).background = (e.E (follow e h), flux (follow e h)) := by
  rw [show (A.writeRequest r).background = A.chart r.background from rfl, charge_at e A hr]
  have hrb := (RegularSlices.inBall_congr p.background).mpr p.inside
  obtain ⟨F, _, hF⟩ := e.strongAnalytic.energy
  have hE : e.E (energyData c r.background) = e.E (follow e h) := by
    rw [← hF _ hrb, ← hF _ p.inside,
      SmallBranch.coordinates_congr hrb.1 p.inside.1 p.background]
  have hP : flux (energyData c r.background) = flux (follow e h) := by
    unfold flux
    apply integral_congr_ae
    filter_upwards [p.background] with k hk
    unfold ScalarModel.sq
    rw [hk]
  rw [hE, hP]

/-- Evaluate the actual prescription after reading back the marked data.
The unchanged request fields carry the controls, clock, records and costs. -/
structure SameRequest (r r' : Request x.H) : Prop where
  request : r' = r
  stock : r'.stock = r.stock
  operation : HEq (x.Q.operation r') (x.Q.operation r)
  conditional : ConditionalOutput x r' = ConditionalOutput x r

theorem SameRequest.of_eq {r r' : Request x.H} (hr : r' = r) : SameRequest r r' :=
  ⟨hr, congrArg Request.stock hr, operation_congr hr, congrArg (ConditionalOutput x) hr⟩

theorem Change.request_at (A : Change) (r : Request x.H) (hr : r.background ∈ A.chart.source) :
    SameRequest r (A.readRequest (A.writeRequest r)) :=
  SameRequest.of_eq (A.read_written r hr)

theorem Change.request_at_triple {A B C : Change} (h : A.Matches B C) (r : Request x.H)
    (hr : r.background ∈ (A.chart.trans B.chart).source) :
    SameRequest r (C.readRequest (B.writeRequest (A.writeRequest r))) := by
  rw [A.requests_at_triple h r hr]
  exact C.request_at r (h _ hr).1

/-- The classical transitions of this realization have genuine open partial
presentations. Their physical dynamics uses the supplied tangent of this same
background. The section contract applies only on the chart domains. -/
structure OnSections (S : History → Tangent) : Prop where
  transitions : ∀ A ∈ x.θ.classical.transitions, ∃ B : Change, B.Presents A
  evolution : Linearizes e S

theorem OnSections.markedRequest {S : History → Tangent} (P : OnSections e S)
    {d h : History} {r : Request x.H} (p : AtMark e d h r)
    {a : SectionChange} (ha : a ∈ x.θ.classical.transitions) (hr : r.background ∈ a.source) :
    ∃ A : Change, A.Presents a ∧ SameRequest r (A.readRequest (A.writeRequest r)) ∧
      chargeIn e A (A.writeRequest r).background = (e.E (follow e h), flux (follow e h)) := by
  obtain ⟨A, hA⟩ := P.transitions a ha
  exact ⟨A, hA, A.request_at r (hA.source ▸ hr), p.charge e A (hA.source ▸ hr)⟩

theorem OnSections.markedTriple {S : History → Tangent} (P : OnSections e S)
    {d h : History} {r : Request x.H} (p : AtMark e d h r)
    {a b s : SectionChange} (ha : a ∈ x.θ.classical.transitions)
    (hb : b ∈ x.θ.classical.transitions) (hs : s ∈ x.θ.classical.transitions)
    (hcomp : Transport.second a b s) (hr : r.background ∈ a.source)
    (ht : a.chart r.background ∈ b.source) :
    ∃ A B C : Change, A.Presents a ∧ B.Presents b ∧ C.Presents s ∧
      SameRequest r (C.readRequest (B.writeRequest (A.writeRequest r))) ∧
      chargeIn e C (B.writeRequest (A.writeRequest r)).background = (e.E (follow e h), flux (follow e h)) := by
  obtain ⟨A, hA⟩ := P.transitions a ha
  obtain ⟨B, hB⟩ := P.transitions b hb
  obtain ⟨C, hC⟩ := P.transitions s hs
  have h := A.matches_of_second hA hB hC hcomp
  have hd : r.background ∈ (A.chart.trans B.chart).source := by
    rw [A.composite_source]
    refine ⟨hA.source ▸ hr, ?_⟩
    change A.chart r.background ∈ B.chart.source
    rw [hB.source, hA.point hr]
    exact ht
  refine ⟨A, B, C, hA, hB, hC, A.request_at_triple h r hd, ?_⟩
  rw [A.requests_at_triple h r hd]
  exact p.charge e C (h _ hd).1

end Actual

end QG.Canonical.Section
