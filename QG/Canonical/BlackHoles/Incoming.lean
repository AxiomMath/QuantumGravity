import QG.ScalarModel.BlackHoles.Retarded

/-! The advanced affine label and the continuation from the moving exterior cut. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff Classical
open QG.ScalarModel

namespace QG.Canonical.Incoming

def markInterval (l : BH.Tag) (η : ℝ → ℝ) (start : ℝ) : Set ℝ :=
  Set.Icc start (η (BH.M l * (BH.last l + 2)))

def cut (d : BH.Taper) (m : ℝ → ℝ) (z : ℝ) : BH.Plane :=
  (z, d.D * m z)

def exterior (d : BH.Taper) (l : BH.Tag) (m η : ℝ → ℝ) : Set BH.Plane :=
  {p | η p.1 ≤ η (BH.M l * (BH.last l + 2)) ∧ d.D * m p.1 ≤ p.2}

def speed {d : BH.Taper} (S : BH.Static d) (m : ℝ → ℝ) (p : BH.Plane) : ℝ :=
  BH.fieldN S m p * BH.fieldF S m p / 2

def staticIntegrand {d : BH.Taper} (S : BH.Static d) (l : BH.Tag) (x : ℝ) : ℝ :=
  Real.exp (-BH.Jprofile S x / (BH.M l)^2) * (1 - S.b x) /
    (1 - 2 / x + 2 * BH.Iprofile S x / ((BH.M l)^2 * x))

structure Trace {d : BH.Taper} (S : BH.Static d) (l : BH.Tag)
    (m η t mark : ℝ → ℝ) (start : ℝ) where
  V : BH.Plane → ℝ
  smooth : ∀ p ∈ exterior d l m η,
    ∃ O : Set BH.Plane, IsOpen O ∧ p ∈ O ∧ ContDiffOn ℝ ∞ V O
  speedPos : ∀ p ∈ exterior d l m η, 0 < speed S m p
  radialPos : ∀ p ∈ exterior d l m η, 0 < BH.dr V p
  transport : ∀ p ∈ exterior d l m η, BH.dv V p - speed S m p * BH.dr V p = 0
  logTransport : ∀ p ∈ exterior d l m η,
    BH.dv (Real.log ∘ BH.dr V) p - speed S m p * BH.dr (Real.log ∘ BH.dr V) p =
      BH.dr (speed S m) p
  staticPast : ∀ p ∈ exterior d l m η, η p.1 ≤ -1 →
    IntervalIntegrable (staticIntegrand S l) volume d.D (p.2 / BH.M l) ∧
      V p = p.1 - t start + BH.M l * (∫ x in d.D..(p.2 / BH.M l), staticIntegrand S l x)
  markValue : ∀ σ ∈ markInterval l η start, mark σ = V (cut d m (t σ))
  markSmooth : ContDiffOn ℝ ∞ mark (markInterval l η start)
  markPos : ∀ σ ∈ markInterval l η start, 0 < deriv mark σ
  markChain : ∀ σ ∈ markInterval l η start,
    HasDerivAt mark
      (m (t σ) * (speed S m (cut d m (t σ)) + d.D * deriv m (t σ)) *
        BH.dr V (cut d m (t σ))) σ

structure Bounds (l : BH.Tag) (m η t mark : ℝ → ℝ) (start : ℝ) (B : ℕ → ℝ) : Prop where
  relativeRate : ∀ σ ∈ markInterval l η start,
    |deriv mark σ / m (t σ) - 1| ≤ B 0 * (1 + Real.log (m (t σ))) / (m (t σ))^2
  logRate : ∀ j : ℕ, 1 ≤ j → ∀ σ ∈ markInterval l η start,
    |iteratedDeriv j (Real.log ∘ deriv mark) σ| ≤ B j / (m (t σ))^2

variable {d : BH.Taper} {S : BH.Static d} {l : BH.Tag}
  {m η t mark : ℝ → ℝ} {start : ℝ}

structure Continuation (T : Trace S l m η t mark start)
    (u : BH.Plane → BH.Plane) (Ψ : BH.Modes) : Prop where
  positive : ∀ p ∈ exterior d l m η, start ≤ η p.1 →
    ∀ i ∈ d.list, ∀ k > (0 : ℝ),
      IntervalIntegrable (BH.jin k) volume (mark (η p.1)) (T.V p) ∧
        Ψ i k p = Ψ i k (u (η p.1, d.D)) + (∫ v in mark (η p.1)..T.V p, BH.jin k v)

variable {T : Trace S l m η t mark start} {u : BH.Plane → BH.Plane} {Ψ : BH.Modes}

theorem Continuation.negative (h : Continuation T u Ψ)
    {p : BH.Plane} (hp : p ∈ exterior d l m η) (hstart : start ≤ η p.1)
    {i : BH.Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    IntervalIntegrable (fun v => conj (BH.jin k v)) volume (mark (η p.1)) (T.V p) ∧
      conj (Ψ i k p) =
        conj (Ψ i k (u (η p.1, d.D))) + (∫ v in mark (η p.1)..T.V p, conj (BH.jin k v)) := by
  obtain ⟨hIntegral, hMode⟩ := h.positive p hp hstart i hi k hk
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff] at hIntegral ⊢
    exact Complex.conjLIE.integrable_comp_iff.mpr hIntegral
  · rw [intervalIntegral.intervalIntegral_conj, ← map_add]
    exact congrArg (starRingEnd ℂ) hMode

theorem Continuation.atCut (h : Continuation T u Ψ)
    {σ : ℝ} (hσ : σ ∈ markInterval l η start) (ht : η (t σ) = σ)
    {i : BH.Multiplet} (hi : i ∈ d.list) {k : ℝ} (hk : 0 < k) :
    Ψ i k (cut d m (t σ)) = Ψ i k (u (σ, d.D)) := by
  have hp : cut d m (t σ) ∈ exterior d l m η := by
    change η (t σ) ≤ η (BH.M l * (BH.last l + 2)) ∧ d.D * m (t σ) ≤ d.D * m (t σ)
    exact ⟨ht.symm ▸ hσ.2, le_rfl⟩
  have hstart : start ≤ η (cut d m (t σ)).1 := ht.symm ▸ hσ.1
  have hMode := (h.positive (cut d m (t σ)) hp hstart i hi k hk).2
  change Ψ i k (cut d m (t σ)) = Ψ i k (u (η (t σ), d.D)) +
    (∫ v in mark (η (t σ))..T.V (cut d m (t σ)), BH.jin k v) at hMode
  simpa only [ht, ← T.markValue σ hσ, intervalIntegral.integral_same, add_zero] using hMode

/-- `sp:IV:exterior:eq:striptrial` and `sp:IV:exterior:eq:capshock`, in the clock whose
turn starts at −1. The shock reaches 3 after the delay from D and precedes the logarithmic
rest. -/
def prehistory (S : BH.Static d) (l : BH.Tag) (start C : ℝ) : Prop :=
  0 < C ∧ IntervalIntegrable (staticIntegrand S l) volume 3 d.D ∧
    start = -1 - C * Real.log (BH.M l) - (∫ x in (3:ℝ)..d.D, staticIntegrand S l x)

def earlier (U : BH.Radial) (q p : BH.Plane) := q.1 < p.1 ∧ U q < U p

/-- Retarded Volterra equation in (s,x). The Jacobian −Uₓ cancels the denominator of −L/Uₓ
from `sp:IV:exterior:sec:capvac`. -/
def response (slab : Set BH.Plane) (U L : BH.Radial) (G : BH.Kernel) : Prop :=
  Measurable (Function.uncurry G) ∧
  (∃ C : ℝ, ∀ p ∈ slab, ∀ q ∈ slab, |G p q| ≤ C) ∧
  ∀ p ∈ slab, ∀ q ∈ slab,
    let box := {r ∈ slab | earlier U q r ∧ earlier U r p}
    let term := fun r => L r * G r q
    IntegrableOn term box ∧
    G p q = if earlier U q p then 1 - (∫ r in box, term r) else 0

def interiorTest (slab : Set BH.Plane) (f : BH.Radial) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ slab

def column (ψ : ℝ → BH.Plane → ℂ) (f : BH.Radial) (k : ℝ) :=
  ∫ p, f p • ψ k p

/-- The incoming amplitude already includes √(k/4π). Square integrability
is the homogeneous half-derivative test on the combined primitive. -/
def commutator (slab : Set BH.Plane) (ψ : ℝ → BH.Plane → ℂ) (G : BH.Kernel) : Prop :=
  ∀ f, interiorTest slab f →
    (∀ k > 0, Integrable (fun p => f p • ψ k p)) ∧
    MemLp (column ψ f) 2 (volume.restrict (Set.Ioi 0)) ∧
    ∀ g, interiorTest slab g →
      let skew := fun z : BH.Plane × BH.Plane =>
        f z.1 * g z.2 * (G z.1 z.2 - G z.2 z.1)
      Integrable skew ∧
      2 * (∫ k in Set.Ioi (0:ℝ), column ψ f k * conj (column ψ g k)).im =
        -(∫ z, skew z) / 2

def Retarded (S : BH.Static d) (l : BH.Tag) (m η : ℝ → ℝ) (start : ℝ)
    (u : BH.Plane → BH.Plane) (speed B : BH.Radial) (Ψ : BH.Modes) : Prop :=
  let times := Set.Ioo start (η (BH.M l * (BH.last l + 2)))
  let slab := times ×ˢ Set.Ioo d.collar d.D
  ∃ U : BH.Radial, ContDiffOn ℝ ∞ U (closure slab) ∧
    (∀ x ∈ Set.Icc d.collar d.D, U (start,x) = -2 * BH.M l * x) ∧
    (∀ p ∈ slab, BH.dr U p < 0 ∧ BH.dv U p + speed p * BH.dr U p = 0) ∧
    ∀ i ∈ d.list, ∃ G,
      let E := BH.potential d.ζ i.1 i.2 (BH.background S m) Prod.snd
      let L := fun p => B p * E (u p) / 2
      response slab U L G ∧ commutator slab (fun k => Ψ i k ∘ u) G

end QG.Canonical.Incoming
