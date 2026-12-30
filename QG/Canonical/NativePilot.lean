import QG.Canonical.Native
import QG.Canonical.PilotAdmission

/-! Pilot conditions for Theorem 16(iii). Count removal for the complete installed pilot.
-/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Canonical.NativePilot

open ScalarModel ScalarModel.Shares ScalarModel.Null Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)
open PilotAdmission (StageInstrument history resultCount)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
variable {e : Background x} {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
variable {N : ℕ} {L C : ℝ}

abbrev Grant (x : Realized c) := ℕ → ℝ → Fin 5 → Fin 6 → Native.Grant x

/-- Keep the actual phase sectors and bounded drive, with the finite
free field wait in the ordered integral equation. -/
structure Flight (a : Arm w L) (κ : Native.Index x) where
  U : Fin a.P → ℝ → Unitary x.H x.H
  ordered : ∀ j, ∀ t ∈ Set.Icc (L*a.start) (L*a.stop), ∀ v,
    let f := fun s => κ.wait (L*a.start-s) (a.H j s (U j s v))
    IntervalIntegrable f volume (L*a.start) t ∧
    κ.wait (L*a.start-t) (U j t v) = v + (-Complex.I/c.hbar) • (∫ s in L*a.start..t, f s)

variable (T : PilotPlan w P N L C)

abbrev Prefix (i : Fin 6) := ↥(T.records.image (fun r => prefixRecord r i))
abbrev Flights := ∀ κ : Native.Index x, ∀ i : Fin 6, ∀ r : Prefix T i,
  T.authorized i r.val → Flight (T.arms i r.val) κ
abbrev Instruments (x : Realized c) := Native.Index x → Fin 6 → StageInstrument x

/-- Use the same coherent sum over the installed phase register as
`Arm.branch`, with the finite propagators replacing the continuum ones. -/
def armBranch (a : Arm w L) (U : Fin a.P → ℝ → Unitary x.H x.H) (m : ℕ) : Op x.H :=
  if m < a.P then
    ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*m*j.val/a.P)) •
      unitaryOp (U j (L*a.stop))
  else 0

theorem armBranch_actual (a : Arm w L) (m : ℕ) : armBranch a a.U m = a.branch m := rfl

def branch (F : Flights T) (κ : Native.Index x) (i : Fin 6) (r : Prefix T i) (m : ℕ) : Op x.H :=
  let a := T.arms i r.val
  if h : T.authorized i r.val then armBranch a (F κ i r h).U m
  else if m = 0 then unitaryOp (κ.wait (L*(a.stop-a.start))) else 0

def InstrumentLaw (F : Flights T) (I : Instruments x) : Prop :=
  ∀ κ i (r : Prefix T i), ∀ D : Set ℕ, MeasurableSet D → ∀ B,
    ((I κ i).event (history i r.val) D).pull B =
      ∑ m ∈ Finset.range (resultCount T i r.val),
        if m ∈ D then oneKraus (branch T F κ i r m) B else 0

theorem prefixHistory (i : Fin 6) (r : Record) : history i (prefixRecord r i) = history i r := by
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j < i.val
  · simp [history, prefixRecord, hj, Fin.lt_def]
  · simp [history, hj]

theorem retainedEvent {F : Flights T} {I : Instruments x} (h : InstrumentLaw T F I)
    (κ : Native.Index x) (i : Fin 6) (r : ↥T.records) (D : Set ℕ) (hD : MeasurableSet D)
    (B : Op x.H) :
    let past : Prefix T i := ⟨prefixRecord r.val i, Finset.mem_image_of_mem _ r.property⟩
    ((I κ i).event (history i r.val) D).pull B =
      ∑ m ∈ Finset.range (resultCount T i past.val),
        if m ∈ D then oneKraus (branch T F κ i past m) B else 0 := by
  dsimp only
  rw [← prefixHistory i r.val]
  exact h κ i ⟨_, Finset.mem_image_of_mem _ r.property⟩ D hD B

def interstageWait (κ : Native.Index x) (r : Record) (i : Fin 6) : Pull x.H x.H :=
  let last := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r).stop
  pullOp (κ.wait (L*((T.arms i r).start-last)))

def eventPull (I : Instruments x) (κ : Native.Index x) (r : Record) (i : Fin 6) : Pull x.H x.H :=
  interstageWait T κ r i ∘ ((I κ i).event (history i r) {r i}).pull

def completePull (I : Instruments x) (κ : Native.Index x) (r : Record) : Pull x.H x.H :=
  (List.ofFn (eventPull T I κ r)).foldr Function.comp
    (pullOp (κ.wait (L*(T.finish-(T.arms 5 r).stop))))

/-- Read different bounded observables on the retained records of the
same trial, with each output still weighted by its record probability. -/
def read (pull : Record → Pull x.H x.H) (ρ : State x.H)
    (B : ↥T.records → Op x.H) : ℂ :=
  ∑ r : ↥T.records, ρ.read (pull r.val (B r))

def WholeLimit (I : Instruments x) (actual : Fin 6 → StageInstrument x) : Prop :=
  ∀ (ρ : State x.H) (ε : ℝ), 0 < ε → Native.EventuallyBoth fun κ =>
    ∀ (B : ↥T.records → Op x.H), (∀ r, ‖B r‖ ≤ 1) →
      ‖read T (completePull T I κ) ρ B - read T (PilotAdmission.completePull T actual) ρ B‖ < ε

theorem actualRead {actual : Fin 6 → StageInstrument x} (h : PilotAdmission.InstrumentLaw T actual)
    (ρ : State x.H) (B : ↥T.records → Op x.H) :
    read T (PilotAdmission.completePull T actual) ρ B = read T (fun r => oneKraus (T.outcome r)) ρ B := by
  unfold read
  exact Finset.sum_congr rfl fun r _ => by rw [h.complete r.val r.property]

/-- The granted implementation agrees with the fixed finite family at
the actual request history, including the whole event and all subevents. -/
def OnInput (G : Fin 6 → Native.Grant x) (I : Fin 6 → StageInstrument x) (J : Instruments x)
    (levels : ∀ i r, PilotAdmission.PhaseLevels T i r) (β : P.box) (ρ : State x.H) (base : ℝ) : Prop :=
  PilotPrice T ρ base ∧ ∀ i, ∀ r ∈ T.records.image (fun r => prefixRecord r i),
    0 < PilotAdmission.prefixWeight T ρ i r → ∃ stock peak,
      PilotAdmission.Quote T i r (levels i r) ρ stock peak ∧
      G i (PilotAdmission.request T i r β stock (I i) peak) (fun K =>
        ∀ κ D, MeasurableSet D → ∀ B,
          ((K κ).event (history i r) D).pull B = ((J κ i).event (history i r) D).pull B)

theorem OnInput.actual {G : Fin 6 → Native.Grant x} {g : Fin 6 → Request x.H → Prop}
    {I : Fin 6 → StageInstrument x} {J : Instruments x} {levels : ∀ i r, PilotAdmission.PhaseLevels T i r}
    {β : P.box} {ρ : State x.H} {base : ℝ} (h : OnInput T G I J levels β ρ base)
    (hg : ∀ i req H, G i req H → g i req) : PilotAdmission.OnInput T g I levels β ρ base := by
  refine ⟨h.1, fun i r hr hp => ?_⟩
  obtain ⟨stock, peak, hquote, hgrant⟩ := h.2 i r hr hp
  exact ⟨stock, peak, hquote, hg i _ _ hgrant⟩

/-- Choose the native family and the whole limit on the installed pilot
before selecting the background, message, blank or reached record. -/
def OnNetwork (U : Network w S P) (G : Grant x) : Prop :=
  ∀ᶠ n in atTop, ∀ L h d,
    let A := U.system n L h
    let T := A.pilot d
    ∃ (I : Fin 6 → StageInstrument x) (J : Instruments x) (F : Flights T),
      PilotAdmission.InstrumentLaw T I ∧ InstrumentLaw T F J ∧ WholeLimit T J I ∧
      ∃ levels : ∀ i r, PilotAdmission.PhaseLevels T i r,
        ∀ β : P.box,
          let W := A.write β
          let base := stateMean W.field x.D.energy
          (∀ input : State (U.k n).Message, ∀ ρ, Reduced (atPilot T W) input ρ →
            OnInput T (G n L d) I J levels β ρ base) ∧
          (∃ blank : State x.H, Reduced (waitMap x (L*T.ready)) W.field blank ∧
            OnInput T (G n L d) I J levels β blank base)

theorem OnNetwork.actual {U : Network w S P} {G : Grant x} {g : PilotAdmission.Grant x}
    (h : OnNetwork U G) (hg : ∀ n L d i req H, G n L d i req H → g n L d i req) :
    PilotAdmission.OnNetwork U g := by
  filter_upwards [h] with n hn
  intro L hL d
  obtain ⟨I, J, F, hI, _, _, levels, hinputs⟩ := hn L hL d
  refine ⟨I, hI, levels, fun β => ?_⟩
  obtain ⟨hm, blank, hb, hbGrant⟩ := hinputs β
  exact ⟨fun ρ pilot hp => (hm ρ pilot hp).actual _ (hg n L d), blank, hb,
    hbGrant.actual _ (hg n L d)⟩

end QG.Canonical.NativePilot
