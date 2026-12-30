import QG.Canonical.BlackHoles.ClockChart
import QG.Canonical.BlackHoles.OldGrid

/-! Sorting for Theorem 16. One coherent padded register before all restrictions, including
the cut immediately after the final old cell. See `sp:V:one-collection`. The old clock and
the emitted angular partner occupy distinct slots. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical
namespace QG.Canonical.PaddedSort
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F}

abbrev Key (B : QG.Canonical.BH.System w f J F) := QG.Canonical.BH.IdleLaw.Live B
abbrev Symbol := QG.ScalarModel.BH.IdleLaw.Word × Option ℕ

def number (a : ℂ) (n : ℕ) := a^n / Real.sqrt n.factorial

/-- The joint inverse has already removed the entire old free phase.
Pull the packet on the last old surface back to the frozen field. -/
def toFrozen (c : Constants) (R t : ℝ) (V : Amp) :=
  freeFlight (-c.length * (t*R^3)) V

/-- Old letters before the clock are occupations in the freely returned
train. The final old digit contains the residual old wave and clock.
New letters encode one emitted word and, on crossing, its angular partner. -/
structure Layout (T : QG.Canonical.BH.IdleLaw.Table B) (R : ℝ) (P : Tape)
    (settings : Finset (Key B)) (lastOld : Fin P.n) (release : Key B → ℕ → Fin P.n) where
  later : ∀ j, lastOld < j → P.time lastOld < P.time j
  covered : ∀ j, lastOld < j → ∃ s ∈ settings, ∃ k < (T.atKey s).noSlots, release s k = j
  identify : Fin (P.digits lastOld) → Option (Key B)
  defaults : P.String
  decode : ∀ j, Fin (P.digits j) → Symbol
  faithful : ∀ j, lastOld < j → Function.Injective (decode j)
  empty : ∀ j, lastOld < j → decode j (defaults j) = (0, none)
  grid : OldGrid.Grid R P lastOld
  oldMode : Key B → OldGrid.Early P lastOld → Amp
  modeDef : ∀ s ∈ settings, ∀ j,
    let t := P.time lastOld
    oldMode s j = toFrozen c R t
      (dilate (length c R)
        (mode B.H (grid.harmonic j) (bandWave (grid.band j) (grid.place j))))
  oldGram : ∀ s ∈ settings, ∀ j k,
    pairAmp (oldMode s j) (oldMode s k) = if j = k then 1 else 0
  encode : ∀ s, (T.atKey s).partnerFrame.Index ↪ ℕ
  residual : Key B → Fin (P.digits lastOld) → Four → Mat3 → PartnerFrame.Signs → x.H.E
  residualBasis : ∀ s ∈ settings, ∀ a b, identify a = some s → identify b = some s →
    let μ := volume.prod ((T.atKey s).frame.μ.prod (Measure.count : Measure PartnerFrame.Signs))
    MemLp (fun p : Four × Mat3 × PartnerFrame.Signs => residual s a p.1 p.2.1 p.2.2) 2 μ ∧
    (∫ p : Four × Mat3 × PartnerFrame.Signs, ⟪residual s a p.1 p.2.1 p.2.2, residual s b p.1 p.2.1 p.2.2⟫_ℂ ∂μ) =
      if a = b then 1 else 0
  residualVacuum : ∀ s ∈ settings, ∀ a q g e, ∀ v, Amplitude v →
    ∀ j, ∀ z : ℂ,
    ⟪residual s a q g e, x.F.expVec (v + z • oldMode s j)⟫_ℂ =
      ⟪residual s a q g e, x.F.expVec v⟫_ℂ
  old : Key B → P.String → Four → Mat3 → PartnerFrame.Signs → x.H.E
  oldMatrix : ∀ s ∈ settings, ∀ a, grid.accepts a → ∀ q g e v, Amplitude v →
    ⟪old s a q g e, x.F.expVec v⟫_ℂ = ⟪residual s (a lastOld) q g e, x.F.expVec v⟫_ℂ *
      ∏ j : OldGrid.Early P lastOld, number (pairAmp (oldMode s j) v) (a j.1).val

variable {T : QG.Canonical.BH.IdleLaw.Table B} {R : ℝ} {P : Tape}
    {settings : Finset (Key B)} {lastOld : Fin P.n} {release : Key B → ℕ → Fin P.n}
    (L : Layout T R P settings lastOld release)

def Layout.symbol (s : Key B) (a : P.String) (k : ℕ) :=
  L.decode (release s k) (a (release s k))

def Layout.accepts (s : Key B) (a : P.String) : Prop :=
  L.identify (a lastOld) = some s ∧ L.grid.accepts a ∧
  (∀ t ∈ settings, t ≠ s → ∀ k < (T.atKey t).noSlots,
    a (release t k) = L.defaults (release t k)) ∧
  PartnerHistory.Separated (T.atKey s).ports (T.atKey s).noSlots (fun k => (L.symbol s a k).1) ∧
  (∃ b < (T.atKey s).noSlots, ∃ j, (L.symbol s a b).2 = some (L.encode s j)) ∧
  ∃ m : ℕ → ℕ, m 0 = (T.atKey s).initial ∧ m (T.atKey s).noSlots = 0 ∧
    ∀ k < (T.atKey s).noSlots,
      let u := L.symbol s a k
      (∀ j ∈ u.1.support, 0 < j.2) ∧
      m (k+1) + index u.1 = m k ∧
      (0 < m k → 0 < transition (T.atKey s).gates (m k) u.1) ∧
      (u.2.isSome ↔ threshold s.val < mass s.val (m k) ∧ mass s.val (m (k+1)) ≤ threshold s.val)

/-- The only nonzero summand for an accepted string is its crossing
slot and the corresponding angular and sign row. -/
def Layout.emitted (s : Key B) (a : P.String) :=
  let M := T.atKey s
  ∑ b ∈ Finset.range M.noSlots, ∑ j : M.partnerFrame.Index,
    if (L.symbol s a b).2 = some (L.encode s j) then
      M.history.vector M.noSlots (fun k => (L.symbol s a k).1) b j
    else 0

def Layout.vector (s : Key B) (a : P.String) (p : Four × Mat3 × PartnerFrame.Signs) :=
  if L.accepts s a then
    (T.atKey s).join.joint.pair (L.old s a p.1 p.2.1 p.2.2) (L.emitted s a)
  else 0

theorem Layout.singleSetting {s t : Key B} {a : P.String}
    (hs : L.accepts s a) (ht : L.accepts t a) : s = t :=
  Option.some.inj (hs.1.symm.trans ht.1)

end QG.Canonical.PaddedSort
