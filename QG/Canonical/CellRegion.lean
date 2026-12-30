import QG.Canonical.RadialDelay

/-! The free multiplication region of the fitted trial and the free reserve geometry before
the choice of smaller protected radial spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.CellRegion
open QG.ScalarModel RadialDelay

structure Profiles where
  step : ℝ → ℝ
  stepSmooth : ∀ m : ℕ, ContDiff ℝ m step
  stepRange : ∀ z, step z ∈ Set.Icc 0 1
  stepIncreasing : Monotone step
  stepLower : ∀ z ≤ 1, step z = 0
  stepUpper : ∀ z ≥ 2, step z = 1
  turn : ℝ → ℝ
  turnSmooth : ∀ m : ℕ, ContDiff ℝ m turn
  turnRange : ∀ z, turn z ∈ Set.Icc 0 (Real.pi / 2)
  turnIncreasing : Monotone turn
  turnLower : ∀ z ≤ 0, turn z = 0
  turnUpper : ∀ z ≥ 1, turn z = Real.pi / 2
  lambda : ℕ → ℝ → ℝ
  lambdaSmooth : ∀ j (m : ℕ), ContDiff ℝ m (lambda j)
  lambdaRange : ∀ j z, lambda j z ∈ Set.Icc 0 1
  lambdaSupport : ∀ j : ℕ, 3 ≤ j → tsupport (lambda j) ⊆ Set.Ioo ((2 * (j : ℝ))⁻¹) j
  lambdaCore : ∀ j : ℕ, 3 ≤ j → ∀ z ∈ Set.Icc ((j : ℝ)⁻¹) ((j : ℝ) / 2), lambda j z = 1
  epsilon : ℕ → ℝ
  epsilon_pos : ∀ j, 0 < epsilon j
  epsilon_decreasing : Antitone epsilon
  epsilon_limit : Tendsto epsilon atTop (𝓝 0)
  epsilon_small : ∀ j ≥ 3, 4 * epsilon j < (j : ℝ) ^ (-2 : ℤ)

def scale (i : ℕ) : ℝ := (2 : ℝ)^i

def bandScale (j : ℕ) : ℝ := Real.exp ((j : ℝ) ^ (3/4 : ℝ))

/-- The single soft-leg taper with the exterior value `q = 1`. -/
def theta (F : Profiles) (j : ℕ) (ω : ℝ) : ℝ :=
  if ω ≤ 0 then 0 else
    let b := 8 * Real.log (bandScale j)
    F.step (ω * Real.exp ((j : ℝ)^4)) * Real.cos (F.turn ((Real.log ω - b) / b))

/-- The wave-vector argument is measured in inverse Planck lengths. The energy
weight is measured in Planck masses using the physical one-leg energy. -/
def omega (c : Constants) (r : ℝ) (k : Space3) : ℝ := r * (c.length * ‖k‖)

def weightedEnergy (c : Constants) {n : ℕ} (r : ℝ) (f : ℝ → ℝ) (k : Shell n) : ℝ :=
  (∑ i, legEnergy c (k i) * f (omega c r (k i))) / r

def U (c : Constants) (F : Profiles) (j : ℕ) {n : ℕ} (r : ℝ) (k : Shell n) : ℝ :=
  weightedEnergy c r (fun ω => F.lambda j ω ^ 2) k

def V (c : Constants) (F : Profiles) (j : ℕ) {n : ℕ} (r : ℝ) (k : Shell n) : ℝ :=
  weightedEnergy c r (fun ω => theta F j ω ^ 2) k

def vectorV (c : Constants) (F : Profiles) (j : ℕ) {n : ℕ} (r : ℝ) (k : Shell n) : Space3 :=
  r⁻¹ • ∑ i, (legEnergy c (k i) * theta F j (omega c r (k i)) ^ 2) • unitDirection (k i)

def D (c : Constants) (F : Profiles) (j : ℕ) {n : ℕ} (r : ℝ) (k : Shell n) : ℝ :=
  V c F j r k ^ 2 - ‖vectorV c F j r k‖ ^ 2

/-- This carrier test reads all legs and uses the full free energy. A closed
interval represents the interval witness, including its possible endpoints. -/
def carrier (c : Constants) (W : Windows) (start : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  let E := energy c k
  let h := fun i => legEnergy c (k i)
  start ≤ E ∧ 5 ≤ n ∧ (n : ℝ) ≤ E^3 ∧
    (1 + (W.stage ((n : ℝ) ^ (1/4 : ℝ)) : ℝ))⁻¹ ≤ E^2 / n ∧
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (Real.log E)^3 / E ∧
      hi - lo ≤ E ^ (-(3/2 : ℝ)) ∧
      E/4 ≤ ∑ i ∈ Finset.univ.filter (fun i => h i ∈ Set.Icc lo hi), h i

def dyadRegion (c : Constants) (W : Windows) (F : Profiles) (a carrierStart : ℝ)
    (i : ℕ) {n : ℕ} (k : Shell n) : Prop :=
  let r := scale i
  let j := W.stage r
  k ∉ windowSet c W n ∧ ¬carrier c W carrierStart k ∧
    5 ≤ n ∧ energy c k / r ∈ Set.Icc (a/2) (2*a) ∧
    a/8 ≤ U c F j r k ∧ 2 * F.epsilon j ≤ D c F j r k

def activeSet (c : Constants) (W : Windows) (F : Profiles) (a carrierStart : ℝ)
    (trialPower n : ℕ) : Set (Shell n) :=
  {k | ∃ i ≥ trialPower, dyadRegion c W F a carrierStart i k}

/-- The free reserve geometry. The cell and reserve start are tested by the
caller on the same mesh. This predicate precedes any choice of radial width. -/
def reserve (c : Constants) (d : ℝ) {n : ℕ} (k : Shell n) : Prop :=
  let E := energy c k
  let h := fun i => legEnergy c (k i)
  let tiny := Finset.univ.filter fun i => h i < d ^ (-4 : ℤ)
  n = 4 ∨ ∃ m : ℕ, n = m + 4 ∧ d^8 < (m : ℝ) ∧ tiny.card = m ∧
    (∑ i ∈ tiny, h i) < E/100 ∧ ∀ i ∉ tiny, h i ∈ Set.Ioo (E/8) (3*E/8)

/-- `active` is the free multiplication projector on the given Fock carrier.
The sector equation uses the same windows, stages and profiles at every dyad. -/
structure Data {c : Constants} (x : Realized c) (W : Windows) (a : ℝ) (trialPower : ℕ) where
  a_pos : 0 < a
  profiles : Profiles
  stage_min : ∀ t > (0 : ℝ), 3 ≤ W.stage t
  carrierStart : ℝ
  carrierStart_pos : 0 < carrierStart
  measurable : ∀ n, MeasurableSet (activeSet c W profiles a carrierStart trialPower n)
  active : Op x.H
  projection : IsSelfAdjoint active ∧ active * active = active
  wave : ∀ n v, x.F.wave n (active v) =ᵐ[volume] fun k =>
    if k ∈ activeSet c W profiles a carrierStart trialPower n then x.F.wave n v k else 0

end QG.Canonical.CellRegion
