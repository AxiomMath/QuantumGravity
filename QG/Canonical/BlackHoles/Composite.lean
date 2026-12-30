import QG.ScalarModel.PassiveChanges
import QG.Canonical.BlackHoles.Recenter
import QG.Canonical.BlackHoles.CommonSchedule

/-! Volume V · Finite-rank readings. The mean comes from the trial, the Hessian from the
background, and both covariances from separate preparations against the true unloaded
ground at the same resolution. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Canonical.BH.Calibration
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Composite

variable {c : Constants} {x : Realized c} {P : ScalarModel.BH.Shape} {δ J : ℝ}
  {g : ScalarModel.BH.Geometry P δ} {w : ScalarModel.Field x} {A : Continuation g J}
  {a : ℝ} {p : Prior} {n k : ℕ}

abbrev Laws := Amp → Measure ℝ

/-- Use the undisturbed physical wait for both a loaded column and the blank. -/
def column (w : ScalarModel.Field x) (a R t : ℝ) (v : x.H.E) : Laws :=
  fun f => (w.Φ (dilate (length c R) f)).law (x.wait (length c R * (t-a)) v)

def incoming (w : ScalarModel.Field x) (A : Continuation g J) (a R t : ℝ) :=
  column w a R t (fresh w R (A.y a))

def controlLaw (T : Control p w A a n) (R t : ℝ) : Laws :=
  fun f => linear w a R t f (T.ρ R)

def mean (μ : Laws) (f : Amp) := firstMoment (μ f) id
def centred (μ : Laws) (f : Amp) := ∫ s, (s - mean μ f)^2 ∂μ f

def net (μ ν : Laws) (f h : Amp) :=
  ((centred μ (f+h) - centred ν (f+h)) - (centred μ (f-h) - centred ν (f-h))) / 4

def curvature (z : Data k) (U : Data k → ℝ) (f : Fin k → Amp) (μ ν : Laws) :=
  let H := fderiv ℝ (fderiv ℝ U) z
  let e := fun i => Pi.single i (1:ℝ)
  (∑ i, ∑ j, H (e i) (e j) * net μ ν (f i) (f j)) / 2

def background (A : Continuation g J) (t : ℝ) (f : Fin k → Amp) : Data k :=
  fun i => ell units (f i) (A.y t)

def raw (A : Continuation g J) (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ) (μ ν : Laws) :=
  U (fun i => mean μ (f i) / R) + curvature (background A t f) U f μ ν / R^2

def correction (T : Control p w A a n) (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ) :=
  let z := background A t f
  fderiv ℝ U z (fun i => meanChange T R t (f i)) +
    curvature z U f (controlLaw T R t) (column w a R t x.o)

def composite (T : Control p w A a n) (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ)
    (μ : Laws) :=
  raw A R t f U μ (column w a R t x.o) - correction T R t f U / R^2

/-- The passive formula uses the observed net covariance of the same
control as the subtraction. The calibration change carries both terms. -/
theorem recalibrated (h : Transport.priorInvariant) (T : Control p w A a n)
    (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ)
    (C D : Data k → Data k)
    (hc : ContDiffAt ℝ 2 C (background A t f))
    (hd : ContDiffAt ℝ 2 D (C (background A t f)))
    (hid : ∀ᶠ y in 𝓝 (background A t f), D (C y) = y)
    (hu : ContDiffAt ℝ 2 U (background A t f)) :
    let z := background A t f
    let v := fun i => meanChange T R t (f i)
    let M := fun i j => net (controlLaw T R t) (column w a R t x.o) (f i) (f j)
    Transport.adjustment (U ∘ D) (C z)
      (Transport.newMean C z v M) (Transport.newCovariance C z M) =
        correction T R t f U :=
  h k C D _ hc hd hid U hu _ _

/-- Exact comparison with the flat-variance formula when the blank variance is the
stipulated flat one. The formula above uses its measured value. -/
theorem flatBlankAdjustment (T : Control p w A a n) (R t : ℝ)
    (f : Fin k → Amp) (U : Data k → ℝ)
    (hb : ∀ v, centred (column w a R t x.o) v = normAmp v ^ 2) :
    let var := fun v => centred (controlLaw T R t) v - normAmp v ^ 2
    correction T R t f U = Transport.adjustment U (background A t f)
      (fun i => meanChange T R t (f i))
      (fun i j => (var (f i + f j) - var (f i - f j)) / 4) := by
  simp only [correction, curvature, net, hb, Transport.adjustment]

/-- Compare editions on the same scalar data and measured entrance state. -/
theorem agreesAtFlatBlank (T : Control p w A a n) {A₀ : ScalarModel.BH.Continuation g J}
    (B : Table p w A₀ a n) (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ)
    (hy : A.y t = A₀.y t) (hs : T.ρ R = B.ρ R)
    (hb : ∀ v, centred (column w a R t x.o) v = normAmp v ^ 2) :
    correction T R t f U = Composite.shift B R t f U := by
  rw [flatBlankAdjustment T R t f U hb, Transport.actualShift]
  unfold background
  simp only [meanChange, controlLaw, centred, mean,
    Composite.change, Composite.covariance, Composite.variance, hs, hy]

/-- Two experiments use the same correction even on the diagonal. -/
theorem sameSubtraction (T : Control p w A a n) (R t : ℝ) (f : Fin k → Amp)
    (U : Data k → ℝ) (μ ν : Laws) :
    composite T R t f U μ - composite T R t f U ν =
      raw A R t f U μ (column w a R t x.o) - raw A R t f U ν (column w a R t x.o) := by
  simp only [composite, sub_sub_sub_cancel_right]

def domains (μ : Laws) (f : Amp) :=
  IsProbabilityMeasure (μ f) ∧ Integrable id (μ f) ∧ Integrable (fun u => u^2) (μ f)

def tests (μ : Laws) (f : Fin k → Amp) :=
  ∀ i, domains μ (f i) ∧ ∀ j, domains μ (f i + f j) ∧ domains μ (f i - f j)

/-- Fixed before any receiver, shape, read date or finite list. -/
structure Ladder where
  index : ℝ → ℕ
  increasing : Monotone index
  tends : Tendsto index atTop atTop
  slow : subpower atTop id (fun R => (index R:ℝ)) 0

theorem ladder (P : ℕ → ℝ → Prop) (C : ℕ → ℝ) (h : ∀ n, ∀ᶠ R in atTop, P n R) :
    ∃ l : Ladder, subpower atTop id (fun R => C (l.index R)) 0 ∧
      ∀ᶠ R in atTop, ∀ n ≤ l.index R, P n R := by
  obtain ⟨r, m, t, s, b, u⟩ := commonSchedule P C h
  exact ⟨⟨r, m, t, s⟩, b, u⟩

variable (l : Ladder) (T : ∀ n, Control p w A a n)

def reading (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ) :=
  composite (T (l.index R)) R t f U (incoming w A a R t)

theorem applied (R t : ℝ) (f : Fin k → Amp) (U : Data k → ℝ) :
    reading l T R t f U =
      raw A R t f U (incoming w A a R t) (column w a R t x.o) -
        correction (T (l.index R)) R t f U / R^2 := rfl

theorem determined {T' : ∀ n, Control p w A a n} (R t : ℝ) (f : Fin k → Amp)
    (U : Data k → ℝ) (h : (T (l.index R)).ρ R = (T' (l.index R)).ρ R) :
    reading l T R t f U = reading l T' R t f U := by
  have eq : controlLaw (T (l.index R)) R t = controlLaw (T' (l.index R)) R t := by
    funext u
    exact congrArg (linear w a R t u) h
  simp only [reading, composite, correction, meanChange, eq, h]

/-- For a relative first variation the two experiments share the
vacuum force. The second variation propagates the covariance difference.
Use amplitude directions in the energy-coordinate flow. -/
def relative (D : Control p w A a n) (t : ℝ) (f : Amp) :=
  multiplier D.diff D.mass * signal ((A.tangent a t).direct D.velocity) f +
    D.diff.contract (fun v => iteratedDeriv 2
      (fun r => ell units f (A.flow a t (packet (A.y a) v r))) 0) / 2

def unshiftedMoment (μ : Laws) (f : Amp) (j : ℕ) :=
  fun z : ℝ => |z - mean μ f| ^ j

def momentPrice (μ : Laws) (f : Amp) (j : ℕ) (B : ℝ) :=
  Integrable (unshiftedMoment μ f j) (μ f) ∧ (∫ z, unshiftedMoment μ f j z ∂μ f) ≤ B

def comparison (D : Control p w A a n) (R t : ℝ) (f : Amp) (ε : ℝ) :=
  let u := controlLaw D R t
  let v := incoming w A a R t
  let h := (A.tangent a t).inverse f
  |R * (mean u f - mean v f) - relative D t f| ≤ ε ∧
    |centred u f - gaussian p n (A.tangent a p.date) h| ≤ ε ∧
    |centred v f - normAmp h^2| ≤ ε ∧
    |centred (column w a R t x.o) f - normAmp f^2| ≤ ε

structure Setting (p : Prior) (l : Ladder) (w : ScalarModel.Field x) (A : Continuation g J) (a : ℝ) where
  control : ∀ n, Control p w A a n
  fixed : ∀ n, fixedStep (control n)
  entryMean : ∀ f, Annular f → Tendsto (fun R =>
    let D := control (l.index R)
    meanChange D R a f - multiplier D.diff D.mass * signal D.velocity f) atTop (𝓝 0)

variable (p : Prior) (w : ScalarModel.Field x) (A : Continuation g J)

/-- One staircase for both trials, every regular atlas and every
receiver. Test the physical preparation and the actual transported
moments on that staircase over compact entrance and observation dates. -/
def checked (M : ∀ a, Setting p l w A a) :=
  ∀ K : Set ℝ, IsCompact K →
    (∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      let D := (M a).control (l.index R)
      physical D R ∧ |energyError D R| ≤ ε) ∧
    (∀ f, Annular f → ∀ j : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K, ∀ t ∈ K,
      let D := (M a).control (l.index R)
      let u := controlLaw D R t
      let v := incoming w A a R t
      let r := column w a R t x.o
      comparison D R t f ε ∧ momentPrice u f j (R^ε) ∧
        momentPrice v f j (R^ε) ∧ momentPrice r f j (R^ε)) ∧
    (∀ k (f : Fin k → Amp), (∀ i, Annular (f i)) →
      ∀ᶠ R in atTop, ∀ a ∈ K, ∀ t ∈ K,
        let D := (M a).control (l.index R)
        tests (controlLaw D R t) f ∧ tests (incoming w A a R t) f ∧
          tests (column w a R t x.o) f) ∧
    (∀ f h, Annular f → Annular h → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        let D := (M a).control (l.index R)
        |net (controlLaw D R p.date) (column w a R p.date x.o) f h| ≤ ε) ∧
    ∃ d > (0:ℝ), ∃ B, ∀ a ∈ K,
      onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧ ∀ n, ((M a).control n).agrees (A.solve a)

def measurements := ∃ M, checked l p w A M

variable {l p w A}

theorem measurements.atDate (h : measurements l p w A) (a : ℝ) :
    Nonempty (Setting p l w A a) := by
  obtain ⟨M, _⟩ := h
  exact ⟨M a⟩

/-- Each compatibility test is on the same measured laws as the
reading. The incoming mean is the measured trial mean. -/
theorem measurements.observation (h : measurements l p w A) (a t : ℝ)
    (f : Fin k → Amp) (hf : ∀ i, Annular (f i)) (U : Data k → ℝ) :
    ∃ M : Setting p l w A a, ∀ᶠ R in atTop,
      let D := M.control (l.index R)
      let μ := incoming w A a R t
      let ν := column w a R t x.o
      physical D R ∧ tests (controlLaw D R t) f ∧ tests μ f ∧ tests ν f ∧
      reading l M.control R t f U = raw A R t f U μ ν - correction D R t f U / R^2 := by
  obtain ⟨M, all⟩ := h
  obtain ⟨charged, _, lists, _⟩ := all {a,t} ((Set.finite_singleton t).insert a).isCompact
  refine ⟨M a, ?_⟩
  filter_upwards [charged 1 one_pos, lists k f hf] with R hR legal
  obtain ⟨hu,hv,ho⟩ := legal a (by simp) t (by simp)
  exact ⟨(hR a (by simp)).1, hu, hv, ho, applied l (M a).control R t f U⟩

end QG.Canonical.BH.Calibration
