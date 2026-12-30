import QG.ScalarModel.Motion

/-! Theorem 4. Joint spectral laws, fixed incident vectors, sharp graphs and the rare pair.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c}

def dated : History → History
  | [] => []
  | a :: tail => (a.1, a.2 + duration tail) :: dated tail

def closing (c : Constants) (d : History) : Prop :=
  (∀ a ∈ d, Annular (amplitude c.hbar a.1)) ∧
    ((dated d).map (fun a => freeFlight a.2 (amplitude c.hbar a.1))).sum =ᵐ[volume] 0

def scalarList (c : Constants) (d : History) : Prop :=
  ∀ a ∈ d, ScalarOnly (amplitude c.hbar a.1)

def ReturnWave (e : Background x) (d : History) (r : Amp) : Prop :=
  Amplitude r ∧ SmoothEnergy (toEnergy c r) ∧ ∀ n, ∃ B, ∀ᶠ b in 𝓝[≠] (0 : ℝ),
    let y := follow e (scaled b d)
    let u := y - b ^ 2 • toEnergy c r
    Regular e (scaled b d) ∧ Amplitude (toAmp c u) ∧ X n u ∧
      normAmp (toAmp c u) + xNorm n u ≤ B * |b| ^ 3

def dot4 (a b : Four) := a.1 * b.1 + ⟪a.2,b.2⟫_ℝ
def quantum (c : Constants) (k : Space3) : Four := c.hbar • nullVec k
def meanCharge (c : Constants) (r : Amp) : Four := ∫ k, sq r k • quantum c k
def quadCharge (c : Constants) (r : Amp) (u : Four) : ℝ :=
  ∫ k, dot4 u (quantum c k) ^ 2 * sq r k

def characteristic (μ : Measure Four) (u : Four) : ℂ := ∫ p, cis (dot4 u p) ∂μ

def WeakMoments (μ : ℕ → Measure Four) (ν : Measure Four) : Prop :=
  (∀ f : Four → ℝ, Continuous f → (∃ B, ∀ p, |f p| ≤ B) →
    Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 (∫ p, f p ∂ν))) ∧
  ∀ a : Index → ℕ, let f := fun p => ∏ i, at4 p i ^ a i
                   Integrable f ν ∧ (∀ᶠ n in atTop, Integrable f (μ n)) ∧
                   Tendsto (fun n => ∫ p, f p ∂μ n) atTop (𝓝 (∫ p, f p ∂ν))

def BorelWeight (j : ℝ) (f : Four → ℂ) : Prop :=
  Measurable f ∧ ∀ p ∈ cone, ‖f p‖ ≤ (1 + p.1) ^ j

def WeightedTV (μ : ℕ → Measure Four) (ν : Measure Four) : Prop :=
  ∀ j : ℝ, 0 ≤ j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ f, BorelWeight j f →
    Integrable f (μ n) ∧ Integrable f ν ∧ ‖(∫ p, f p ∂μ n) - ∫ p, f p ∂ν‖ < ε

def countScale (L b : ℕ → ℝ) (n : ℕ) := L n * (b n) ^ 2

variable (w : Field x) (e : Background x)

def exitRun (d : History) (L b : ℝ) := run w L (scaled b d)
def exitLaw (d : History) (L b : ℝ) := x.C.charge.law (exitRun w d L b x.o)
def scaledLaw (d : History) (L b : ℝ) := (exitLaw w d L b).map fun p => L • p

def LargeCharge (d : History) (r : Amp) (L b : ℕ → ℝ) (v : x.H.E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let a := L n * b n ^ 4
    chargeRms x (exitRun w d (L n) (b n) (x.F.scaling (L n) v))
      (a • meanCharge c r) (a * ε)

def Many (d : History) (r : Amp) (L b : ℕ → ℝ) : Prop :=
  (∀ v ∈ (x.F.energy.power (5/3)).domain, LargeCharge w d r L b v) ∧
    let μ := fun n => exitLaw w d (L n) (b n)
    ((0 < (meanCharge c r).1 ∧ (∀ n, |b n| = L n ^ (-1/4 : ℝ))) →
      Tendsto (fun n => (μ n).real {p | (meanCharge c r).1 / 2 < p.1}) atTop (𝓝 1)) ∧
    ∃ ν, IsProbabilityMeasure ν ∧
      (∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2)) ∧
      WeakMoments (fun n => (μ n).map (fun p =>
        (b n ^ 2)⁻¹ • (p - ∫ z, z ∂μ n))) ν

def Poisson (d : History) (r : Amp) (L b : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ ν, IsProbabilityMeasure ν ∧
    (∀ u, characteristic ν u = Complex.exp ((s ^ 2 : ℝ) *
      ∫ k, (cis (dot4 u (quantum c k)) - 1) * sq r k)) ∧
    WeightedTV (fun n => scaledLaw w d (L n) (b n)) ν ∧
    Tendsto (fun n => (exitLaw w d (L n) (b n)).real {p | p.1 = 0}) atTop
      (𝓝 (Real.exp (-s ^ 2 * normAmp r ^ 2)))

def Outgoing (d : History) (r : Amp) (L b γ : ℕ → ℝ) (m : ℝ) (v : x.H.E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    x.F.energy.graphBound m
      (cis (-γ n) • comoving x (L n) (unitaryOp (exitRun w d (L n) (b n))) v -
        x.F.D (countScale L b n • r) (x.F.free (duration d) v)) ε

def BoundedCounts (L b : ℕ → ℝ) := ∃ B, ∀ n, countScale L b n ≤ B

def Project (k : Space3) : Mat3 :=
  Matrix.of fun i j => kr i j - k i * k j / ‖k‖ ^ 2

def TTproject (k : Space3) (A : Mat3) : Mat3 :=
  let P := Project k
  P * A * P - ((P * A).trace / 2) • P

def openLeg (c : Constants) (d : History) (l : Space3) (A : ℝ) (neg : Bool) : ℂ :=
  ((dated d).map fun a =>
    let f := amplitude c.hbar a.1
    cis (-a.2 * A) * (if neg then conj (f (-l) sc) else f l sc)).sum

def rarePair (c : Constants) (d : History) (z : Space3 × Space3) (i j : Axis) : ℂ :=
  let l := z.1 + z.2
  let A := ‖z.1‖ + ‖z.2‖
  let Q := TTproject z.1 (Matrix.of fun a b => l a * l b)
  (-c.kappa * Real.sqrt c.hbar * Q i j /
    (2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) * Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖l‖)) : ℝ) *
    (openLeg c d l A false / (A - ‖l‖ : ℝ) + openLeg c d l A true / (A + ‖l‖ : ℝ))

def pairSq (c : Constants) (d : History) (z : Space3 × Space3) : ℝ :=
  ∑ i, ∑ j, ‖rarePair c d z i j‖ ^ 2

def Rare (d : History) (r : Amp) (L b : ℕ → ℝ) : Prop :=
  ∀ j ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ a, BorelWeight j a → a 0 = 0 →
    let s := countScale L b n
    let first := fun k => a (quantum c k) * sq r k
    let pair := fun z : Space3 × Space3 =>
      a (quantum c z.1 + quantum c z.2) * pairSq c d z
    Integrable first ∧ Integrable pair ∧ Integrable a (scaledLaw w d (L n) (b n)) ∧
    ‖(∫ p, a p ∂scaledLaw w d (L n) (b n)) - s ^ 2 * (∫ k, first k) -
      b n ^ 2 * (∫ z, pair z)‖ < ε * (b n ^ 2 + s ^ 2)

def SharpReturns : Prop :=
  (∀ q ∈ Set.Ico (0 : ℝ) (5/3), ∃ d r L b, closing c d ∧ ReturnWave e d r ∧
    SmallSignal L b ∧ Tendsto (countScale L b) atTop atTop ∧
    ∃ v ∈ (x.F.energy.power q).domain, ¬ LargeCharge w d r L b v) ∧
  ∀ m > (0 : ℝ), ∀ q ∈ Set.Ico (0 : ℝ) (5*m/3), ∃ d r L b,
    closing c d ∧ ReturnWave e d r ∧ SmallSignal L b ∧ BoundedCounts L b ∧
    ∀ γ, ∃ v ∈ (x.F.energy.power q).domain, ¬ Outgoing w d r L b γ m v

def Radiation : Prop :=
  SharpReturns w e ∧
  (∀ T > (0 : ℝ), ∀ y, Amplitude y → ∀ ε > (0 : ℝ),
    ∃ d r, Forward d ∧ duration d = T ∧ closing c d ∧ ReturnWave e d r ∧
      normAmp (toEnergy c r - y) < ε ∧ (TensorOnly y → scalarList c d)) ∧
  ∀ d, closing c d → ∃ r, ReturnWave e d r ∧ (scalarList c d → TensorOnly r) ∧
    ∀ L b, SmallSignal L b →
    (Tendsto (countScale L b) atTop atTop → Many w d r L b) ∧
    (∀ s, Tendsto (countScale L b) atTop (𝓝 s) → Poisson w d r L b s) ∧
    (BoundedCounts L b → ∃ γ, ∀ m : ℝ, 0 ≤ m →
      ∀ v ∈ (x.F.energy.power (5*m/3)).domain, Outgoing w d r L b γ m v) ∧
    (scalarList c d → Tendsto (countScale L b) atTop (𝓝 0) → Rare w d r L b)

theorem takeZeroReturn (c : Constants) : closing c [] := by
  simp [closing, dated]

end QG.ScalarModel
