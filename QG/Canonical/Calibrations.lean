import QG.Canonical.LabTrials
import QG.Canonical.CellPatterns
import QG.Canonical.InstalledSupply

/-! Volume III · Supplementary occupied and blank tests on the controller of the long runs.
-/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal
namespace QG.Canonical.Timing
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {j n : ℕ} {δ : ℝ} {β : Type} [Fintype β]

/-- Compare both faces and both flag rows of the same offer at the actual
guard date. Every later reading uses this fresh instrument. -/
def offerAt (T : Installation w ι) (z : Check) (direct : Bool) (ρ : State x.H)
    (j n : ℕ) (δ : ℝ) (axes : Set ι) (zero : β) (inputs : Set (State (Register β)))
    {press : β → (ι → ℕ) → ι → ℕ}
    (grid : TrialGrid T.modes) (t : ℝ) (o : Fresh T.modes press) :=
  let S := physicalS j
  let centre := c.length • z.centre S n direct
  let r := c.length * cell S n
  let σ := o.supply.stock
  let bad := if z.site.accept then o.reject else o.accept
  let p := grid.entrance direct
  let lit := fun a ν =>
    covers p.dials ν n (targetRow S p.tag p.switch a) δ ∧
    covers grid.endDials ν n (targetRow S grid.endTag grid.endSwitch a) δ
  Disjoint (grid.slots direct) axes ∧
    o.supply.localAt o.split (supportedLabels x (Metric.ball centre r)) ∧
    Reduced (waitMap x ((t+S)*c.length)) ρ σ ∧
    FiniteCharge x σ ∧ lit t σ ∧
    (∃ P, T.modes.check {v | ∀ i ∈ axes, v i = 0} P ∧
      1 - probability σ P + probability σ (bad.adjoint*bad) ≤ δ) ∧
    (∀ b ∈ Set.Icc (-S) t, ∃ ν, Reduced (waitMap x ((b+S)*c.length)) ρ ν ∧
      FiniteCharge x ν ∧ Prices x j δ σ ν ∧ lit b ν) ∧
    ∀ input ∈ inputs, ∀ b ∈ Set.Icc t (z.whenRead S n .second + window S n),
      ∃ debit work, passageDebit o.supply o.split zero input (b-t) debit work j δ ∧
        ∃ ν, Reduced (o.output (b-t)) input ν ∧ lit b ν

def portTest (T : Installation w ι) (z : Check) (direct : Bool)
    (ρ : State x.H) (j n : ℕ) (δ : ℝ) (grid : TrialGrid T.modes) (S₀ : Set ι)
    (press : β → (ι → ℕ) → ι → ℕ) (zero : β) (inputs : Set (State (Register β)))
    (shot : ℝ → TrialShot x)
    (history : (t : ℝ) → Fresh T.modes press → Prop)
    (want : Use → Pull (Register β) (Register Report))
    (read : Use → Channel x.H (Register Report) → Prop) (test : Use → Prop) :=
  let S := physicalS j
  let centre := c.length • z.centre S n true
  let M := supportedLabels x (Metric.ball centre (c.length * cell S n))
  ∀ t, |t-z.whenOffered S n direct| ≤ 0.01 * cell S n →
    ∃ o : Fresh T.modes press,
      shot t = trialShot o inputs ρ t (z.whenRead S n .second + window S n) ∧
      offerAt T z direct ρ j n δ S₀ zero inputs grid t o ∧ history t o ∧
      ∀ k, test k → ∀ b, |b-z.whenRead S n k| ≤ window S n / 2 →
        ∃ B, read k B ∧ Accessible M B.pull ∧ o.checked z.site.accept zero B (want k) (b-t) δ inputs

variable {m : ℕ} (T : Installation w ι)
  (U : StockBand T.modes j δ) (F : Spares.Frame U.D m) (σ : State x.H)
  {order : ℕ} (physical : InstalledSupply.Frame U F order) (K : Drive x.H ι)

def extraTests {d : ℕ} (Z : Aperture w j d) (steps : ℕ) (z : Check) (side : Rails ι)
    (ρ τ : State x.H) (n q : ℕ) (grid : TrialGrid T.modes)
    {y : Means ι} {g : List (Step ι)} {l : List (ℝ × ℝ)}
    {H : Circle U.D (physicalS j) δ y g l} (P : Trajectory H)
    (shots : Bool → ℝ → TrialShot x) : Prop :=
  let s := z.site
  let M := T.rails s
  let W := T.write s
  let read := fun I => Terminal T.modes I W true
  let layer := fun last => if last then Use.second else Use.first
  let rails := fun b I =>
    portTest T z b ρ j n δ grid (Set.range (Function.uncurry I)) (pressed I) (0,0)
      allowed (shots b)
      (fun t o => trialHistory U Z steps n q P z grid b ρ τ σ t o allowed)
  match z.port with
  | .standby => ∀ b, rails b (T.station (if b then 1 else 0))
      (fun _ => oneWord) (fun _ => read (T.station 1)) (· = .entry)
  | .paired => ∀ b, rails b (if b then M .entry else side) (wanted s z.second)
      (fun k => if s.coherent ∨ k = .entry then read (M k) else records T.modes W)
      (fun _ => True)
  | .memory last =>
    rails true (M (layer last)) (fun k => if last ∨ k = .first ∨ z.second then oneWord else blankWord)
      (fun k => read (M k)) (fun k => k = layer last ∨ k = .second)
  | .record last =>
    portTest T z true ρ j n δ grid (recordAddresses W last) (loadRecord W last)
      none Set.univ (shots true)
      (fun t o => trialHistory U Z steps n q P z grid true ρ τ σ t o Set.univ)
      (fun k => fromRecord last (z.second && k == .second))
      (fun _ => records T.modes W) (fun k => k = layer last ∨ k = .second)

/-- The calibration uses the fixed library on the same dials that gate
each actual alternative, including the joint terminal read. -/
def trialCells (patterns : CellPatterns.Library) (z : Check) (side : Rails ι)
    (grid : TrialGrid T.modes) (S : ℝ) (n : ℕ) : Prop :=
  let d := c.length * cell S n
  let working := places (wiring T S n) z.site n ∪
    (if z.port = .paired then Set.range (Function.uncurry side) else ∅)
  grid.endTag = patterns.extraTag z none ∧
  patterns.pilotAt T.shapes grid.terminal (c.length • z.centre S n true) d ∧
  ∀ direct, z.alternative direct →
    let entry := (grid.entrance direct).entry
    (grid.entrance direct).tag = patterns.extraTag z (some direct) ∧
    Disjoint (grid.slots direct) working ∧
    patterns.pilotAt T.shapes entry (c.length • z.centre S n direct) d ∧
    CellPatterns.Library.disjointCells T.shapes (working ∪ heads entry ∪ heads grid.terminal) d

/-- The drive, ordinary preparation, frame and energy band are fixed
before the pilot table and before either member of any calibration pair. -/
def calibrations (patterns : CellPatterns.Library) {d : ℕ} (Z : Aperture w j d) (n q steps : ℕ) (C : ℝ)
    (shots : Check → Bool → ℝ → TrialShot x) :=
  let S := physicalS j
  let R := wiring T S n
  ∃ side : Bool → Rails ι, ∀ z : Check, z.local →
    let J := side (z.site.trial == .sender)
    let rows := z.steps R J S n
    (z.port = .paired →
      located T.shapes J (c.length • (z.centre S n false)) (c.length * cell S n) ∧
      patterns.working T.shapes J (c.length • z.centre S n false) (c.length * cell S n) ∧
      separate J (R.stage z.site) ∧
      (z.site.trial = .receiver → ∀ u, u.trial = .writer → R.origin u = J)) ∧
    ∃ y, ∃ grid : TrialGrid T.modes,
      (trialLighting T z S n C grid y ∧ trialCells T patterns z J grid S n) ∧
      ∃ H : Circle U.D S δ y (rows.map Prod.fst) (rows.map Prod.snd),
        uses H K ∧ blockClock U.modes H U.d (.inr z) ∧
        ∃ (ρ τ : State x.H) (P : Trajectory H),
          installedStock x j ρ δ ∧
          (Spares.prepared F U.modes H (.inr z) τ σ ∧ physical.prepared H (.inr z) ρ) ∧
          demodulated U.labels U.E ρ τ δ ∧
          extraTests T U σ Z steps z J ρ τ n q grid P (shots z)

theorem standbyGuard {d q steps : ℕ} {Z : Aperture w j d} {C : ℝ} {shots} {patterns : CellPatterns.Library}
    (h : calibrations T U F σ physical K patterns Z n q steps C shots)
    (z : Check) (valid : z.local) (p : z.port = .standby) :
    ∃ ρ τ, installedStock x j ρ δ ∧ demodulated U.labels U.E ρ τ δ ∧
      ∀ direct t, |t-z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n →
        before U q t ρ τ := by
  obtain ⟨_, all⟩ := h
  obtain ⟨_, _, _, _, _, _, _, ρ, τ, _, installed, _, demodulated, tested⟩ := all z valid
  refine ⟨ρ, τ, installed, demodulated, fun direct t guard => ?_⟩
  unfold extraTests at tested
  rw [p] at tested
  obtain ⟨_, _, _, history, _⟩ := tested direct t guard
  exact history.1

theorem standbyBand {d q steps : ℕ} {Z : Aperture w j d} {C : ℝ} {shots} {patterns : CellPatterns.Library}
    (h : calibrations T U F σ physical K patterns Z n q steps C shots)
    (z : Check) (valid : z.local) (p : z.port = .standby) :
    ∃ ρ τ, installedStock x j ρ δ ∧ demodulated U.labels U.E ρ τ δ ∧
      before U q (link (physicalS j) n - 2*cell (physicalS j) n) ρ τ ∧
      before U q (link (physicalS j) n + 1.6*cell (physicalS j) n) ρ τ := by
  obtain ⟨ρ, τ, stock, ready, tested⟩ := standbyGuard T U F σ physical K h z valid p
  have hwidth : 0 ≤ 0.01 * cell (physicalS j) n := by
    unfold cell link physicalS
    positivity
  have nominal (direct : Bool) :
      before U q (z.whenOffered (physicalS j) n direct) ρ τ :=
    tested direct _ (by simpa only [sub_self, abs_zero] using hwidth)
  exact ⟨ρ, τ, stock, ready, by simpa [Check.whenOffered, p] using nominal false,
    by simpa [Check.whenOffered, p] using nominal true⟩

end QG.Canonical.Timing
