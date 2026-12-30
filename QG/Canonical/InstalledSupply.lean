import QG.Canonical.Spares

/-! Volume III · Finite-plane lemma and the supply for the timed controller. The physical
low fields and the free fields of the separated high packets specify a joint occupation
decomposition on the actual carrier. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Canonical.InstalledSupply
open ScalarModel ScalarModel.Lab
open Timing (Preset)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j m r : ℕ} {ε : ℝ}

/-- The clock block contains the addressed modes and their reflection mates. -/
abbrev Clock (r : ℕ) := (Preset × Frequency r) × Bool
abbrev Low (ι : Type) (m r : ℕ) := (ι ⊕ Fin m) ⊕ Clock r
abbrev Occupations (ι : Type) (m r : ℕ) := (Low ι m r ⊕ Fin 40) → ℕ

def positionLeg (E : Envelopes) (j : ℕ) (i : Fin 40) (X : Space3) : ℂ :=
  (E.ξ ^ (-3/2 : ℝ) : ℝ) * E.F i (E.ξ⁻¹ • (X - centres i)) *
    cis (physicalS j * side i * bandSlot j i * X 2)

/-- Inverse of the one-leg position transform used by Lab.Labels.atFrame. -/
def packetAmp (c : Constants) (E : Envelopes) (j : ℕ) (i : Fin 40) : Amp :=
  fun k a => if a = sc then
    ((physicalS j * c.length / (2 * Real.pi)) ^ (3/2 : ℝ) : ℝ) *
      envelopeTransform (positionLeg E j i) ((physicalS j * c.length) • k)
    else 0

/-- The dyadic shear is supported below this radial upper bound. -/
def lowEdge (x : Realized c) : ℝ :=
  max 1 (c.length * (2 / 2 ^ x.θ.boundary.cut.cut.first))

def cutAmp (c : Constants) (χ : ℝ → ℝ) (f : Amp) : Amp :=
  weightedAmp f (fun k => χ (c.length * ‖k‖))

/-- These quadratures have the creation phase of Lab.excite. -/
def modeQ (f : Amp) : Amp := (Complex.I / Real.sqrt 2) • f
def modeP (f : Amp) : Amp := (-(Real.sqrt 2 : ℂ)⁻¹) • f

def clockAmp (B : Timing.DialBank x r) (i : Clock r) : Amp :=
  if i.2 then realMate (B.f i.1.1 i.1.2) else B.f i.1.1 i.1.2

def sameSpan {α : Type} (q p q' p' : α → Amp) : Prop :=
  ∀ f, (∃ g ∈ Submodule.span ℝ (Set.range q ∪ Set.range p), f =ᵐ[volume] g) ↔
    (∃ g ∈ Submodule.span ℝ (Set.range q' ∪ Set.range p'), f =ᵐ[volume] g)

def pricedAmp (c : Constants) (k : ℕ) (f : Amp) : Amp :=
  weightedAmp f (fun p => (1 + c.length * ‖p‖) ^ k)

def ladderAt {α : Type} (T : Columns x.H (α → ℕ)) (J : Unitary x.H x.H)
    (q p : Spectrum x.H) (i : α) : Prop :=
  ∀ a v,
    let plus := Real.sqrt ((a i : ℝ) + 1) • T.V (changeNumber a i (a i + 1)) v
    let minus := Real.sqrt (a i) • T.V (changeNumber a i (a i - 1)) v
    Graph q.operator (J (T.V a v)) (J ((Real.sqrt 2)⁻¹ • (plus + minus))) ∧
    Graph p.operator (J (T.V a v)) (J ((Complex.I / Real.sqrt 2) • (plus - minus)))

structure Frame (U : Timing.StockBand A j ε) (F : Spares.Frame U.D m) (order : ℕ)
    extends Columns x.H (Occupations ι m U.r) where
  χ : ℝ → ℝ
  cutoff : (∀ n : ℕ, ContDiff ℝ n χ) ∧ (∀ t, χ t ∈ Set.Icc 0 1) ∧
    (∀ t, t ≤ lowEdge x / 2 → χ t = 1) ∧ (∀ t, lowEdge x ≤ t → χ t = 0)
  q : (ι ⊕ Fin m) → Amp
  p : (ι ⊕ Fin m) → Amp
  clock : Clock U.r → Amp
  species : ∀ i,
    ((ScalarOnly (F.q i) ∧ ScalarOnly (F.p i)) → ScalarOnly (q i) ∧ ScalarOnly (p i)) ∧
    ((TensorOnly (F.q i) ∧ TensorOnly (F.p i)) → TensorOnly (q i) ∧ TensorOnly (p i))
  clockSpecies : ∀ i, TensorOnly (clock i)
  skew : Shift (Sum.elim q (modeQ ∘ clock)) (Sum.elim p (modeP ∘ clock))
  corrected : sameSpan (Sum.elim q (modeQ ∘ clock)) (Sum.elim p (modeP ∘ clock))
    (cutAmp c χ ∘ Sum.elim F.q (modeQ ∘ clockAmp U.modes))
    (cutAmp c χ ∘ Sum.elim F.p (modeP ∘ clockAmp U.modes))
  correctedWorking : ∀ i k, k ≤ order →
    let dq := pricedAmp c k (q i - F.q i)
    let dp := pricedAmp c k (p i - F.p i)
    Amplitude dq ∧ Amplitude dp ∧ normAmp dq + normAmp dp ≤ ε
  correctedClock : ∀ i k, k ≤ order →
    let df := pricedAmp c k (clock i - clockAmp U.modes i)
    Amplitude df ∧ normAmp df ≤ ε
  packets : ∀ i,
    let f := packetAmp c U.E j i
    Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
      lowEdge x ≤ c.length * ‖k‖ ∧
      |c.length * ‖k‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
      0 < side i * k 2
  distinctPackets : ∀ i l, i ≠ l →
    Disjoint (tsupport (packetAmp c U.E j i)) (tsupport (packetAmp c U.E j l))
  physicalLow : ∀ i, ladderAt toColumns (LinearIsometryEquiv.refl ℂ x.H.E)
    (w.Φ (Sum.elim q (modeQ ∘ clock) i)) (w.Φ (Sum.elim p (modeP ∘ clock) i)) (.inl i)
  ordinaryHigh : ∀ i, ladderAt toColumns x.J.symm
    (w.freeΦ (modeQ (packetAmp c U.E j i))) (w.freeΦ (modeP (packetAmp c U.E j i))) (.inr i)

variable {U : Timing.StockBand A j ε} {F : Spares.Frame U.D m} {order : ℕ}
  (P : Frame U F order)

def occupied (s : Preset) (k : Frequency r) (b : ι → ℕ) : Occupations ι m r :=
  Sum.elim (Sum.elim (Sum.elim b (fun _ => 0))
    (fun i => if i = ((s, k), false) then 1 else 0)) (fun _ => 1)

/-- The Gaussian ground displaced by the physical p-field through distance a. -/
def coherentCoefficient (a : ℝ) (n : ℕ) : ℂ :=
  (Real.exp (-a ^ 2 / 4) * (a / Real.sqrt 2) ^ n / Real.sqrt n.factorial : ℝ)

def Frame.shiftedColumn {S : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (H : Timing.Circle U.D S ε y g t) (s : Preset) (v : P.rem.E) : x.H.E :=
  ∑' b : ι → ℕ, (∏ i, coherentCoefficient (y i (-1)) (b i)) •
    (∑ k : Frequency U.r, (H.initial k / H.weight U.r) • P.V (occupied s k b) v)

/-- Trace the chosen block out of the true vacuum, then place the shifted
ground pairs, one clock quantum and forty prescribed packets in that block. -/
def Frame.prepared {S : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    (H : Timing.Circle U.D S ε y g t) (s : Preset) (ρ : State x.H) : Prop :=
  ∀ B : Op x.H, ρ.read B = ∑' a,
    ev (P.shiftedColumn H s ((P.V a).toContinuousLinearMap.adjoint x.o)) B

/-- The preparation condition depends only on the normal state. -/
theorem Frame.prepared_congr {S : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    {H : Timing.Circle U.D S ε y g t} {s : Preset} {ρ σ : State x.H}
    (h : P.prepared H s ρ) (hread : ∀ B : Op x.H, σ.read B = ρ.read B) :
    P.prepared H s σ := fun B => (hread B).trans (h B)

/-- Every bounded test annihilating the stated occupations has reading zero. -/
theorem Frame.prepared_read_zero {S : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
    {H : Timing.Circle U.D S ε y g t} {s : Preset} {ρ : State x.H}
    (h : P.prepared H s ρ) (B : Op x.H)
    (vanishes : ∀ b k v, B (P.V (occupied s k b) v) = 0) : ρ.read B = 0 := by
  have killed (v : P.rem.E) : B (P.shiftedColumn H s v) = 0 := by
    let term := fun b : ι → ℕ =>
      (∏ i, coherentCoefficient (y i (-1)) (b i)) •
        (∑ k : Frequency U.r, (H.initial k / H.weight U.r) • P.V (occupied s k b) v)
    change B (∑' b, term b) = 0
    by_cases hs : Summable term
    · rw [B.map_tsum hs]
      simp [term, map_smul, map_sum, vanishes]
    · rw [tsum_eq_zero_of_not_summable hs, map_zero]
  simp only [h B, ev, killed, inner_zero_right, tsum_zero]

end QG.Canonical.InstalledSupply
