import QG.Canonical.Carrier
import QG.Canonical.Calibrations

/-! Theorem 6 · The initial preparation and controller precede every program. Both the
measured dials and the passage use this controller. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal
namespace QG.Canonical
open ScalarModel
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

namespace Timing
open ScalarModel.Lab

/-- Keep the non-link addresses across the two long timetables.
The direct and transverse calibrations at the receiver share them. -/
def presets (T : Installation w ι) (S : ℝ) (n : ℕ) :=
  let R := wiring T S n
  (∀ s, located T.shapes (R.stage s) (c.length • readPoint s S) (c.length * cell S n)) ∧
  ∀ s u, (s.trial = .sender ↔ u.trial = .sender) →
    R.stage s = R.stage u ∧ R.port s = R.port u ∧ R.memories s = R.memories u ∧
    T.output s = T.output u ∧ (s.trial = u.trial →
      R.origin s = R.origin u ∧ T.pilot s = T.pilot u)

/-- A common energy band and one compressed operator run all settings.
The same input slot is used throughout a guard. -/
def runs (patterns : CellPatterns.Library) (T : Installation w ι) (j n q : ℕ) (C δ : ℝ)
    (shots : Check → Bool → ℝ → TrialShot x) :=
  let S := physicalS j
  let R := wiring T S n
  Function.Injective T.label ∧ ∃ U : StockBand T.modes j δ, confined U.E C ∧
    ∃ (m : ℕ) (F : Spares.Frame U.D m) (σ : State x.H),
    ∃ physical : InstalledSupply.Frame U F q, Spares.disjointClock F U.modes ∧
    ∃ K : Drive x.H ι,
    ∃ d steps, ∃ Z : Aperture w j d,
    (pricedMesh Z n q steps U.E.ξ ∧ readBounds Z C ∧ approximates Z T.modes U.modes δ) ∧
    calibrations T U F σ physical K patterns Z n q steps C shots ∧
    ∀ s, joins R s n ∧
      (separate (R.origin s) (R.stage s) ∧ ∀ k, separate (R.stage s) (R.port s k)) ∧
      ∃ Q : PilotGrid T.modes (T.pilot s) n,
        Q.last = T.output s ∧ marked T S n s Q ∧
        (stencil Q R T.shapes s S C ∧ patterns.grid T S n s Q) ∧
        lighting Q s S C (T.label s) (T.switch s) ∧
        printedTimes Q.endRead s S n (T.label s+1) (commands s S n) (T.triggers s) ∧
        ∃ (H : Circle U.D S δ Q.y (actions R s n) (commands s S n)) (τ : State x.H),
          ∃ P : Trajectory H, uses H K ∧ blockClock U.modes H U.d (.inl s) ∧
          (Spares.prepared F U.modes H (.inl s) τ σ ∧
            physical.prepared H (.inl s) (T.install s)) ∧
          demodulated U.labels U.E (T.install s) τ δ ∧
          ∀ t, |t - offer s S n| ≤ 0.01*cell S n →
            let o := T.openAt s t
            o.input = R.origin s ∧
            o.supply.localAt o.split (supportedLabels x
              (Metric.ball (c.length • sourcePoint s S n) (c.length * cell S n))) ∧
            timing Q s S δ (T.label s) (T.switch s) t (T.install s) o ∧
            checkedHistory Z s n t (perCut n steps δ) (T.install s) o ∧
            before U q t (T.install s) τ ∧
            Passage T s S n δ H.Δ t ∧
            ∃ E : Compared U.D o Q.source n S (T.label s) t,
              operated U q (terminal s S n .second + window S n) (T.install s) τ E ∧
              follows U P s τ σ E

def Delivery (patterns : CellPatterns.Library) (T : Installation w ι) (j n q : ℕ) (C δ : ℝ)
    (shots : Check → Bool → ℝ → TrialShot x) :=
  let S := physicalS j
  (Addressed T S n ∧ patterns.installed T S n) ∧
  presets T S n ∧ runs patterns T j n q C δ shots ∧
  ∀ s, ∀ t, |t - offer s S n| ≤ 0.01*cell S n →
    programDebit T s j n δ t ∧ LinkChecks T s S n t δ ∧
    (∀ a ∈ Set.Icc t (terminal s S n .second), Bins T s S n δ t a) ∧
    (∀ input ∈ allowed, ∃ ρ ν,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second - t)) input ρ ∧
      Prints (T.triggers s) 0 ρ ν ∧ ν.real {r | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1-δ ∧
      ∀ D, MeasurableSet D → (T.triggers s |>.event 0 D).pull 1 ∈ T.clock s) ∧
    ∀ k, (∀ a, |a - terminal s S n k| ≤ window S n/2 → terminalTest T s S n k t a δ) ∧
    (s.trial = .long → ∀ g : Metric4, (∀ p : Four, p.1 ∈ Set.Icc (-1:ℝ) 4 → ‖p.2‖ ≤ 100 →
      ∀ i j, |g p i j - flat4 i j| ≤ S ^ (-1+δ)) →
      if s.early then Clearance g (Set.Icc (-1) 4) (offerBox s S n) (readBox s S n k) (1/8)
      else Contact g (offerBox s S n) (readBox s S n k) (1/8))

variable {patterns : CellPatterns.Library} {T : Installation w ι} {s : Program}
    {j n q : ℕ} {C δ : ℝ}
    {shots : Check → Bool → ℝ → TrialShot x}

/-- Select the controller once. The very same end dials give the
probability on both faces and the spectral pullback of each stamp set. -/
theorem measuredGrid (h : Delivery patterns T j n q C δ shots) :
    let S := physicalS j
    ∃ Z : StockBand T.modes j δ, ∀ u,
      ∃ Q : PilotGrid T.modes (T.pilot u) n,
        Q.last = T.output u ∧ (stencil Q (wiring T S n) T.shapes u S C ∧ patterns.grid T S n u Q) ∧
        (∀ D, MeasurableSet D → ((T.triggers u).event 0 D).pull 1 =
          Q.endRead.joint.P (stamp u S n (T.label u+1) (commands u S n) ⁻¹' D)) ∧
        (∃ τ, demodulated Z.labels Z.E (T.install u) τ δ) ∧
        ∀ t, |t - offer u S n| ≤ 0.01 * cell S n →
          timing Q u S δ (T.label u) (T.switch u) t (T.install u) (T.openAt u t) := by
  obtain ⟨Z, _, _, _, _, _, _, _, _, _, _, _, _, valid⟩ := h.2.2.1.2
  refine ⟨Z, fun u => ?_⟩
  obtain ⟨_, _, Q, last, _, grid, _, trigger, _, τ, _, _, _, _, high, acts⟩ := valid u
  exact ⟨Q, last, grid, trigger.2, ⟨τ, high⟩, fun t ht => (acts t ht).2.2.1⟩

omit [Fintype ι] in
/-- Front tags cannot open a disabled offer, even in the wider pass band. -/
theorem closedGate {A : OscFrame w ι} {L : Pilot ι} {o : Opening A}
    {tag : ℤ} {S t : ℝ} {D : Dials A L} {α : Values → ℝ}
    (h : angleDecision D n S tag t o α) {y : Values}
    (off : passes n y (targetRow S tag (fun _ => 0) t) 1) : α y = 0 :=
  (h.2.1 y).2.2 (disabledPilot n S t tag y off)

/-- A successful read has one stamp per command due by the terminal
date, in order, even when the program has no active gates. -/
theorem count {S : ℝ} {r : Stamp}
    (h : onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)) :
    r.1 = (due s S n).length := by
  simpa only [List.length_ofFn] using List.Forall₂.length_eq h

theorem oneSupply (h : Delivery patterns T j n q C δ shots) :
    let S := physicalS j
    let R := wiring T S n
    ∃ (U : StockBand T.modes j δ) (m : ℕ) (F : Spares.Frame U.D m) (σ : State x.H)
      (physical : InstalledSupply.Frame U F q),
      F.read σ 0 0 = 1 ∧ (∀ a i, a (Sum.inr i) ≠ 0 → F.read σ a a = 0) ∧
      (∃ K d steps, ∃ Z : Aperture w j d,
        calibrations T U F σ physical K patterns Z n q steps C shots) ∧
      ∀ u, ∃ (Q : PilotGrid T.modes (T.pilot u) n) (τ : State x.H),
        demodulated U.labels U.E (T.install u) τ δ ∧
        ∃ H : Circle U.D S δ Q.y (actions R u n) (commands u S n),
          physical.prepared H (.inl u) (T.install u) ∧
          ∀ t, |t - offer u S n| ≤ 0.01 * cell S n → Passage T u S n δ H.Δ t := by
  obtain ⟨Z, _, m, F, σ, physical, _, K, d, steps, aperture, _, extra, valid⟩ := h.2.2.1.2
  let v : Program := ⟨false, false, .long, false, fun _ => 0, true, true⟩
  obtain ⟨_, _, _, _, _, _, _, _, H, _, _, _, _, ⟨reset, _⟩, _⟩ := valid v
  obtain ⟨ground, empty, _⟩ := Spares.stock F Z.modes H reset
  refine ⟨Z, m, F, σ, physical, ground, empty, ⟨K, d, steps, aperture, extra⟩, fun u => ?_⟩
  obtain ⟨_, _, Q, _, _, _, _, _, B, τ, _, _, _, ⟨_, ready⟩, high, acts⟩ := valid u
  exact ⟨Q, τ, high, B, ready, fun t ht => (acts t ht).2.2.2.2.2.1⟩

/-- Apply the measured carrier and restart comparison to the very shots
selected in the calibration. The radius bounds may vary afterwards. -/
def trialGeometry (x : Realized c) (shots : Check → Bool → ℝ → TrialShot x)
    (R : Smoothing) (j n : ℕ) (A outer C η δ : ℝ) :=
  let S := physicalS j
  let Q := S * carrier j
  let b := S*c.length
  ∀ z, z.local → ∀ direct, z.alternative direct →
    ∀ t, |t-z.whenOffered S n direct| ≤ 0.01 * cell S n →
      let shot := shots z direct t
      ∀ u v, CarrierInput S Q A u → RestartInput S η v →
        ∃ Z Z', CarrierEstimates c S Q C δ (t/S) u v Z Z' ∧
          ∀ θ,
            ∃ before : AppliedStress.History x R C (cell S n*c.length)
              (Set.Icc (-b) (t*c.length)) (fun p => (Z θ).1 (b⁻¹ • p)),
            ∃ after : AppliedStress.History x R C (cell S n*c.length)
              (Set.Icc (t*c.length) (4*b)) (fun p => (Z' θ).1 (b⁻¹ • p)),
            before.book ∧ after.book ∧
            (∀ a ∈ Set.Icc (-S) t, ∃ ρ,
              Reduced (waitMap x ((a+S)*c.length)) shot.start ρ ∧
              before.Resolved S outer δ a ρ) ∧
            ∀ input ∈ shot.admitted, ∀ a ∈ Set.Icc t shot.stop,
              ∃ ρ, Reduced (shot.field (a-t)) input ρ ∧ after.Resolved S outer δ a ρ

end Timing

/-- One slow design, with graph orders and accuracies increasing along
the same diagonal. The outer multiple of L is arbitrary and precedes
both the scale threshold and the uniform estimate constant. -/
def Laboratory (w : Field x) : Prop :=
  ∃ (patterns : CellPatterns.Library) (n q m : ℕ → ℕ) (R : Lab.Smoothing) (δ : ℕ → ℝ) (C : ℝ)
    (T : ∀ j, Lab.Installation w (Fin (m j)))
    (shots : ℕ → Timing.Check → Bool → ℝ → Timing.TrialShot x),
    Tendsto n atTop atTop ∧ Tendsto q atTop atTop ∧
    subpower atTop physicalS (fun j => (n j:ℝ)) 0 ∧
    0 < C ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    (∀ᶠ j in atTop, 4 ∣ n j ∧ Timing.Delivery patterns (T j) j (n j) (q j) C (δ j) (shots j)) ∧
    ∀ outer > (0:ℝ), ∀ A > (0:ℝ), ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ B > A, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧ Lab.comparison (T j) R j (n j) A outer B (η j) (ε j) ∧
          Timing.trialGeometry x (shots j) R j (n j) A outer B (η j) (ε j)

end QG.Canonical
