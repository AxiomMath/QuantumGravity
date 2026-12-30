import QG.ScalarModel.BlackHoles.Interior
import QG.Canonical.BlackHoles.OpeningFrames
import QG.Canonical.BlackHoles.PartnerFrame
import QG.Canonical.BlackHoles.Capture
import QG.Canonical.BlackHoles.Clock

/-! Volumes IV and V · The old factor and its complementary sections in the unwound
positive chart. Applied charge tests use vector norm on the two readout arms. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal Classical

namespace QG.Canonical.BH.OldSource
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw ScalarModel.Null

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {J : ℝ} {F : Barrier} {B : System w f J F}

/-- The fixed complementary sections contain the angular partner and its
remaining multiplicities. The entrance rotation is the one on `Frames`. -/
structure Sections (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting} {n m : ℕ}
    (frames : IdleLaw.Frames s n m) where
  pre : Iso (Dits n) x.H
  rotate : Mat3 → Unitary x.H x.H
  signed : Commute (unitaryOp (x.θ.boundary.symmetry.sign)) (projector pre)
  rotateOn : ∀ g, spinFrame g → ∀ v, rotate g (pre v) = pre (frames.rotate g v)

abbrev Points := Front.Fine × Four

def measure (a : Inputs B) (R : ℝ) : Measure Points :=
  (a.released.placement R).labelMeasure.prod volume

/-- The physical row equations at the one frozen age. The passive lift
uses the same fixed spectator anchor through this opening. -/
def atFreeze (a : Inputs B) (R : ℝ) (hR : 0 < R) (l : Tag) (hl : valid B.clock.s l)
    (z : ScalarModel.BH.Front.Readout) (u : ℝ) : Prop :=
  let A := a.released.row R hR l hl z
  let y := a.released.optical l hl
  let G := A.flight
  u ∈ Horizontal.ages l ∧
  (∀ v, 0 < deriv (y.coordinate (u/M l)) v) ∧
  (∀ᶠ u' in 𝓝 u, ReleasedColumn.opticalPhaseGap y G.releaseBand G.travelBand G.opticalGap u') ∧
  ReleasedColumn.opticalSquare y u ∧
  (∀ f, G.promptAt u f = ReleasedColumn.promptWaves y G.travelBand u f) ∧
  (∀ h : Fin 5 → Amp,
    (∀ a, Amplitude (h a)) →
    (∀ j g, spin j ∈ (B.designs.design (total l)).list → positiveBand g → tsupport g ⊆ G.releaseBand →
      (∑ a, pairAmp (ReleasedColumn.armMode (c := c) B.H j l
        (ReleasedColumn.flightWaves (B.wave.value l hl) y G.releaseBand G.travelBand u g) a) (h a)) = 0) →
    ∀ v w, ⟪G.fly u v, (List.ofFn fun a : Fin 5 =>
      (G.arms a).pull (unitaryOp (x.F.D (h a)))).prod (G.fly u w)⟫_ℂ =
      (Real.exp (-(∑ a, normAmp (h a)^2)/2) : ℂ) * ⟪v,w⟫_ℂ) ∧
  ∀ j g v, spin j ∈ (B.designs.design (total l)).list → positiveBand g → tsupport g ⊆ G.releaseBand →
    G.fly u (A.band.split.left.pull (unitaryOp (x.F.D (mode B.H j g))) v) =
      (List.ofFn fun k : Fin 5 => (G.arms k).pull (unitaryOp (x.F.D
        (ReleasedColumn.armMode (c := c) B.H j l
          (ReleasedColumn.flightWaves (B.wave.value l hl) y G.releaseBand G.travelBand u g) k)))).prod (G.fly u v)

theorem freezeAnchor (a : Inputs B) {R u v : ℝ} (hR : 0 < R) {l : Tag}
    (hl : valid B.clock.s l) (z : ScalarModel.BH.Front.Readout)
    (freeze : atFreeze a R hR l hl z u) (earlier : v ∈ Horizontal.ages l) :
    let G := (a.released.row R hR l hl z).flight
    ∀ w, G.fly u (G.horizontal.seed w) = G.fly v (G.horizontal.seed w) := by
  dsimp
  intro w
  rw [(a.released.row R hR l hl z).flight.horizontal.fixed u freeze.1,
    (a.released.row R hR l hl z).flight.horizontal.fixed v earlier]

/-- The centre and all fine labels stay on the coherent column. The line
is the analysed fibre of the original input. `Row.conditional` uses the
unmodulated optical output, including the prompt and the horizontal phase
evaluated at the single opening age. The same regrouping as at release
puts the whole optical complement in the left factor. -/
def actual (a : Inputs B) (R : ℝ) (_hR : 0 < R) (s : ScalarModel.BH.IdleLaw.Setting)
    (t : ℝ) (v : x.H.E) (p : Points) : x.H.E :=
  let q := p.1
  let u := p.2.1
  let X := p.2.2
  let l := ReleasedColumn.atAge q t u X
  if valid B.clock.s l then
    if key l = s ∧ selected l ∧ q.2.1 = true ∧ 3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*u then
      let P := a.released.placement R
      let y := a.released.line R t v l.1
      let entered := analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 y u
      let pre := a.released.spatial.read l.1 (total l) l.2.2.1 (a.read.vac entered) (q,X)
      (P.travel l.1).regroup
        (P.residual.pair pre (a.released.frozen (SpatialInput.oldLabel q) a.released.incident.vacuum))
    else 0
  else 0

theorem actualReference (a : Inputs B) {R t ref : ℝ} (hR : 0 < R)
    (s : ScalarModel.BH.IdleLaw.Setting) (v : x.H.E) (p : Points)
    (hl : valid B.clock.s (ReleasedColumn.atAge p.1 t p.2.1 p.2.2))
    (selectedBranch : let l := ReleasedColumn.atAge p.1 t p.2.1 p.2.2
      key l = s ∧ selected l ∧ p.1.2.1 = true ∧ 3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*p.2.1) :
    let l := ReleasedColumn.atAge p.1 t p.2.1 p.2.2
    let P := a.released.placement R
    let entered := analysed B.clock B.Y.Z l.1 (total l) l.2.2.1 (a.released.line R t v l.1) p.2.1
    let pre := (P.source l.1 (total l) l.2.2.1).read (a.read.vac entered) (p.1,p.2.2)
    let A := a.released.row R hR (ReleasedColumn.atAge p.1 ref 0 p.2.2) hl p.1.2.2
    actual a R hR s t v p =
      (P.travel l.1).regroup (P.residual.pair pre (A.conditional (opens s) x.o)) := by
  simp [actual, hl, selectedBranch]
  rw [a.released.sourceCoordinates]
  have frozen := a.released.frozenVacuum R hR p.1 ref 0 p.2.2 hl
  have setting : key (ReleasedColumn.atAge p.1 ref 0 p.2.2) = s := selectedBranch.1
  dsimp only at frozen
  rw [setting] at frozen
  rw [frozen]

/-- The labelled realization acts on the complementary sections alone.
The old slot is the physical travelling output of the same released row. -/
structure Labelled (a : Inputs B) (R : ℝ) (hR : 0 < R) {s : ScalarModel.BH.IdleLaw.Setting} {n m : ℕ}
    {frames : IdleLaw.Frames s n m} (S : Sections x frames) where
  split : Split x.H x.H x.H
  labels : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 (a.released.placement R).labelMeasure

def Labelled.physical {a : Inputs B} {R : ℝ} {hR : 0 < R} {s : ScalarModel.BH.IdleLaw.Setting}
    {n m : ℕ} {frames : IdleLaw.Frames s n m} {S : Sections x frames} (P : Labelled a R hR S)
    (t : ℝ) : Prop :=
  ∀ᵐ p ∂measure a R,
    let l := ReleasedColumn.atAge p.1 t p.2.1 p.2.2
    ∀ hl : valid B.clock.s l,
      key l = s → selected l → p.1.2.1 = true →
      3*Δ B.clock.s l.1 < clockSpeed B.clock.s l.1*p.2.1 →
      atFreeze a R hR l hl p.1.2.2 (opens s) ∧ ∀ U,
        P.split.right.pull U = (a.released.placement R).residual.right.pull U

def reconstruct {a : Inputs B} {R : ℝ} {hR : 0 < R} {s : ScalarModel.BH.IdleLaw.Setting} {n m : ℕ}
    {frames : IdleLaw.Frames s n m} {S : Sections x frames} (L : Labelled a R hR S)
    (old : Fin n → Four → x.H.E) (p : Points) : x.H.E :=
  ∑ j, L.split.pair (L.labels (S.pre (ket j)) p.1) (old j p.2)

def l2Error {α : Type} [MeasurableSpace α] {H : Hilbert} (μ : Measure α)
    (actual expected : α → H.E) : ℝ≥0∞ :=
  if MemLp expected 2 μ ∧ MemLp actual 2 μ then eLpNorm (actual-expected) 2 μ else ⊤

/-- Ordinary flight starts with the phase-removed column. The spatial
translation of the common field is applied only after the two waves mix. -/
def fly (x : Realized c) (u : ℝ) (v : x.H.E) := x.F.free (c.length*u) v

def clipped (R t : ℝ) := min (R^5) (max 0 t)

/-- The comparison target is the entire physical price of the identified
old column. A second flag projection could suppress its orthogonal part. -/
def retainedCharge {H : Hilbert} (V : Iso x.H H) (P U : Op H) (D : Op x.H)
    (v old : x.H.E) := ‖U (P (V v)) - V (D old)‖

instance : MeasurableSpace ScalarModel.BH.IdleLaw.Slot := ⊤

instance (n : ℕ) : MeasurableSpace (Option (Fin n × PartnerFrame.Signs)) := ⊤

abbrev ChannelIndex (n : ℕ) := PartnerFrame.Signs × Option (Fin n × PartnerFrame.Signs)

abbrev ReadPoint (n : ℕ) := ScalarModel.BH.IdleLaw.Slot × Mat3 × ChannelIndex n × Space3 × ℝ

def readMeasure (μ : Measure Mat3) (n : ℕ) : Measure (ReadPoint n) :=
  Measure.count.prod (μ.prod (Measure.count.prod (volume.prod volume)))

/-- Recover the carrier frame, first signs and the stored partner index
when present, retaining the full slot and Fourier variables. -/
structure Inverse {H : Hilbert} (P : Op H) (μ : Measure Mat3) (n : ℕ) (K : Hilbert) where
  read : H.E →L[ℂ] Lp K.E 2 (readMeasure μ n)
  norm : ∀ v, ‖read v‖ = ‖P v‖

end QG.Canonical.BH.OldSource
