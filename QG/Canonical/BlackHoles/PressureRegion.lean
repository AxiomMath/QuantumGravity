import QG.Canonical.BlackHoles.Incoming
import QG.Canonical.BlackHoles.Pressure

/-! The moving point split takes place after the logarithmic rest. The wave history still
carries the shock and the full incoming data. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Canonical.PressureRegion
open QG.ScalarModel.BH

/-- Volume IV (6.51), `sp:IV:eq:static-stress-bounds`. Lower the radial slot with the
stationary metric in the same retarded chart, including the radial shift at the horizon. -/
def staticBase {d : Taper} (S : Static d) (x : ℝ) :=
  baseMetric 1 (fun p => 1 - 2 / p.2) (S.b ∘ Prod.snd) (0,x)

def radialJet (n : ℕ) (f : ℝ → ℝ) :=
  (fun g : ℝ → ℝ => fun x => x * deriv g x)^[n] f

def staticBounds {d : Taper} (S : Static d) (x₀ : ℝ) (C : ℕ → ℝ) :=
  d.collar < x₀ ∧
  ∀ n x, x₀ ≤ x →
    let density := fun u => (S.S u).1 0 0
    let radial := fun u => (staticBase S u * (S.S u).1) 1 1
    let angle := fun u => (S.S u).2
    4 * Real.pi * x^2 * (S.S x).1 1 0 = -statRate d ∧
    |radialJet n density x| * (1+x)^4 ≤ C n ∧
    (|radialJet n radial x| + |radialJet n angle x|) * (1+x)^3 ≤ C n

/-- Preserve arbitrary orders of the two noncommuting scaled derivatives. -/
def scaledJet (m : ℝ → ℝ) (orders : List Bool) (f : Radial) : Radial :=
  orders.foldr (fun time g p => if time then m p.1 * dv g p else p.2 * dr g p) f

def movingBounds {d : Taper} (S : Static d) (m : ℝ → ℝ) (T : Plane → Stress)
    (orders : List Bool) (p : Plane) (ε : ℝ) :=
  let x := pos m p
  let diff := fun q : Plane => T q - (m q.1 ^ 4)⁻¹ • S.S (pos m q)
  let radial := fun q : Plane => (background S m q * (T q).1) 1 1 -
    (m q.1 ^ 4)⁻¹ * (staticBase S (pos m q) * (S.S (pos m q)).1) 1 1
  let price := fun g n => m p.1 ^ 4 * |scaledJet m orders g p| * (1+x)^(n : ℕ)
  (∀ i j, ContDiffAt ℝ orders.length (fun q => (T q).1 i j) p) ∧
  ContDiffAt ℝ orders.length (fun q => (T q).2) p ∧
  (∀ i j, price (fun q => (diff q).1 i j) 2 ≤ ε) ∧
  price (fun q => (diff q).2) 2 ≤ ε ∧
  price (fun q => (diff q).1 0 0) 4 + price radial 4 ≤ ε

structure LabelGate where
  value : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n value
  range : ∀ t, value t ∈ Set.Icc 0 1
  support : tsupport value ⊆ Set.Ioo 0.45 2.1
  plateau : ∀ t ∈ Set.Icc 0.48 2.05, value t = 1

def LabelGate.atTag (G : LabelGate) (l : Tag) := G.value (total l / r l.1)

/-- Check the primitive on the whole outward ray, including its moving
lower endpoint. In particular a bump escaping to infinity must pass the
time regularity test for the actual integral. -/
def radialJets (n : ℕ) (f : Radial) : Prop :=
  let primitive := fun p : Plane => ∫ a in Set.Ioi p.2, f (p.1,a)
  ∀ p : Plane, 0 < p.2 →
    ContDiffAt ℝ n primitive p ∧
    HasDerivAt (fun r => primitive (p.1,r)) (-f p) p.2 ∧
    IntegrableOn (fun a => f (p.1,a)) (Set.Ioi p.2) ∧
    let differentiated := fun a => iteratedDeriv n (fun t => f (t,a)) p.1
    IntegrableOn differentiated (Set.Ioi p.2) ∧
    iteratedDeriv n (fun t => primitive (t,p.2)) p.1 =
      ∫ a in Set.Ioi p.2, differentiated a

/-- The absolute exceptional part controls each differentiated average
before cancellation. The additional radial integrals apply to the density,
radial stress and work terms actually integrated out to infinity. -/
def jetEstimate (μ : Measure Tag) (core : Set Tag) (f : Tag → Plane → ℝ)
    (n : ℕ) (ε : ℝ) (weight : ℝ → ℝ) (integrated : Bool) : Prop :=
  let jet := fun p l => iteratedFDeriv ℝ n (f l) p
  let cost := fun p : Plane => ∫ l in coreᶜ, weight p.2 * ‖jet p l‖ ∂μ
  (∀ p : Plane, 0 < p.2 →
    (∀ᵐ l ∂μ, ContDiffAt ℝ n (f l) p) ∧ Integrable (jet p) μ ∧
    ContDiffAt ℝ n (fun q => ∫ l, f l q ∂μ) p ∧
    iteratedFDeriv ℝ n (fun q => ∫ l, f l q ∂μ) p = ∫ l, jet p l ∂μ ∧
    cost p ≤ ε) ∧
  (integrated → ∀ t : ℝ,
    IntegrableOn (fun a => ∫ l, weight a * ‖jet (t,a) l‖ ∂μ) (Set.Ioi 0) ∧
    IntegrableOn (fun a => cost (t,a)) (Set.Ioi 0) ∧
    (∫ a in Set.Ioi 0, cost (t,a)) ≤ ε)

def postRest (l : Tag) (d : Taper) (m : ℝ → ℝ) : Set Plane :=
  {p | 0 < p.1 ∧ p.1 < M l * (last l + 2) ∧ d.collar * m p.1 < p.2}

theorem postRest_open {l : Tag} {d : Taper} {m : ℝ → ℝ} (hm : Continuous m) :
    IsOpen (postRest l d m) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_const.mul (hm.comp continuous_fst)) continuous_snd))

/-- The time gate and the interior cutoff act at the label's own age
and mass. The physical observation radius stays common across labels. -/
structure Margins (l : Tag) (d : Taper) where
  ending : ℝ → ℝ
  space : 133 * (M l)^2 < last l - 16*K l
  terminal : step (fun u => 1 - ending u) (last l - 16*K l) (last l - 8*K l)
  inner : ℝ
  full : ℝ
  strict : d.collar < inner ∧ inner < full ∧ full < 2
  radial : ℝ → ℝ
  chip : step radial inner full

variable {l : Tag} {d : Taper}

def Margins.timeGate (G : Margins l d) (start : ℝ → ℝ) (z : ℝ) :=
  start (z / M l) * G.ending (z / M l)

def Margins.gate (G : Margins l d) (start m : ℝ → ℝ) (p : Plane) :=
  G.timeGate start p.1 * G.radial (p.2 / m p.1)

/-- On the contributing core the added margins are identically one
locally. The derivatives of both switches are charged on the tails. -/
def Margins.untapered (G : Margins l d) (m : ℝ → ℝ) (p : Plane) :=
  p.1 / M l < last l - 16*K l ∧ G.full * m p.1 < p.2

theorem usedPoint {m : ℝ → ℝ} {χ : Plane → ℝ} {p : Plane}
    (h : tsupport χ ⊆ postRest l d m) (active : p ∈ tsupport χ) :
    0 < p.1 ∧ p.1 < M l * (last l + 2) ∧ d.collar * m p.1 < p.2 :=
  h active

theorem outsideSupport {χ : ℝ → ℝ} {w : ℝ} (h : w ∉ tsupport χ) (n : ℕ) :
    iteratedDeriv n χ w = 0 := by
  have hz : χ =ᶠ[𝓝 w] (0 : ℝ → ℝ) := notMem_tsupport_iff_eventuallyEq.mp h
  rw [hz.iteratedDeriv_eq n, iteratedDeriv_const_zero]

/-- Common collar reads use all larger radii. Fixed-sphere optical and mass
reads also use their own sphere and its exterior, including the displaced
times in the two mass windows. -/
def readingPoints (windows : Set ℝ) (R start fixed : ℝ) (collar : ℝ → ℝ) : Set Plane :=
  let I := Set.Icc start (120 * R^3)
  let join := Set.Icc (120 * R^3) (120 * R^3 + 1)
  let optical := Set.Ioo (0 : ℝ) (100 * R^3)
  let mass := (fun y => y * R^3) '' windows ∪ (fun y => y * R^3 + R) '' windows
  {p | (p.1 ∈ I ∧ collar p.1 ≤ p.2) ∨
    (p.1 ∈ join ∧ collar (120 * R^3) ≤ p.2) ∨ (p.1 ∈ I ∪ optical ∪ mass ∧ fixed ≤ p.2)}

/-- The bridge samples the old stress at its starting date, from each
radius with a nonvanishing old-pressure coefficient out to infinity.
Closure supplies the radii needed for the jets at that boundary. -/
def bridgeRadii (join : ℝ) (use : Plane → ℝ) : Set ℝ :=
  Set.Ici join ∪ {a | ∃ r ≤ a, r ∈ closure (Prod.snd '' Function.support use)}

end QG.Canonical.PressureRegion
