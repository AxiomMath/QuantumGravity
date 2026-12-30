import QG.ScalarModel.Particle

/-! Pair, ordinary and marked invariant kernels. See the exposition from `eq:window`
through `eq:pairkernel`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {r s : ℕ}

def unitDirection (p : Space3) := ‖p‖⁻¹ • p

def boostTo (P q : Four) : Four :=
  let m := invariantMass P
  ((P.1 * q.1 + ⟪P.2,q.2⟫_ℝ) / m,
    q.2 + ((q.1 + ⟪P.2,q.2⟫_ℝ / (P.1 + m)) / m) • P.2)

def rest (P : Four) := boostTo (P.1, -P.2)

def opposite (m : ℝ) (n : Space3) : Shell 2 := ![(m/2) • n, (-m/2) • n]

def Tsoft (p : Four) (l : Space3) :=
  (p.1 - ⟪p.2,l⟫_ℝ)⁻¹ • TTproject l (Matrix.of fun i j => p.2 i * p.2 j)

def softSum (c : Constants) (P : Four) (n l : Space3) :=
  (c.vertex / 2) • ∑ i, Tsoft (boostTo P (nullVec (opposite (invariantMass P) n i))) l

def loopInput (ξ r μ C : ℝ) : ℂ :=
  let a := ![ξ, -ξ*r, -ξ*(1-r)]
  let L := fun i => (Real.log (|a i| / μ^2) : ℂ) - if 0 < a i then Complex.I * Real.pi else 0
  let A : Fin 3 → Fin 3 → ℝ := fun i j => (a i ^ 4 + a j ^ 4) / (8 * a i * a j)
  let B : Fin 3 → ℝ := fun i : Fin 3 =>
    let b := a (i+1)
    let d := a (i+2)
    (163*(b^2+d^2) + 43*b*d) / 960
  (-16 : ℂ) * (∑ i, ∑ j, if i < j then A i j * (L i - L j) ^ 2 else 0) -
    32 * (∑ i, B i * L i) + C * (∑ i, (a i) ^ 2 : ℝ)

def hStar : ℝ := 6 * Real.sqrt 3
def chiConstant (χ : ℝ → ℝ) :=
  2 * Real.eulerMascheroniConstant - Real.log 16 - ∫ b in (1 : ℝ)..2, (χ b - 1)/b

def edgeQ (χ : ℝ → ℝ) (w v : ℝ) :=
  let j := Real.log (1/w)
  2 * χ (v / Real.exp (-j^2)) - χ (v / Real.exp (-2*j^2 + j + chiConstant χ))

structure CollisionData where
  χ : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n χ
  step : Monotone χ ∧ (∀ a ≤ 1, χ a = 0) ∧ (∀ a ≥ 2, χ a = 1)
  μ : ℝ
  contact : ℝ
  edge : ℝ
  small : 0 < μ ∧ 0 < edge ∧ ∀ w ∈ Set.Ioc 0 edge,
    let j := Real.log (1/w)
    2 * Real.exp (-2*j^2 + j + chiConstant χ) < Real.exp (-j^2) ∧
      edgeQ χ w ((1/4) / ((3/4 : ℝ) ^ (3/2 : ℝ))) = 1
  fixedPoint : ℝ
  strength : ℝ
  u : ℝ → ℝ
  positive : 0 < fixedPoint ∧ 0 < strength ∧ (∀ t > 0, 0 < u t) ∧
    ContinuousOn u (Set.Ioi 0) ∧ Tendsto (fun z => u z / z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto u atTop (𝓝 fixedPoint)
  bump : ℝ → ℝ
  adjust : ℝ → ℝ
  adjustment : (∀ n : ℕ, ContDiff ℝ n bump ∧ ContDiffOn ℝ n adjust (Set.Ioi 0)) ∧
    tsupport bump ⊆ Set.Ioo (1/3) (2/3) ∧ (∀ t, 0 ≤ bump t) ∧ bump ≠ 0 ∧
    (∃ T ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ T, adjust t = 0) ∧
    ∃ b B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |adjust t| ≤ B * t ^ 3 * (1+|Real.log t|)^b
  R : ℕ → ℝ
  Rs : ℝ
  decreasing : Antitone R ∧ (∀ n, 0 < R n) ∧ 0 < Rs
  ratio : ℝ → ℝ → ℝ
  ceiling : ℝ → ℝ
  windows : (∀ n : ℕ, ContDiffOn ℝ n (Function.uncurry ratio)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧ ContDiff ℝ n ceiling) ∧
    (∀ᶠ t in 𝓝[>] 0, ceiling t = 1) ∧ (∀ t ≥ 1/2, ceiling t = 0) ∧
    ∀ t ∈ Set.Ioo 0 (1/2), tsupport (ratio t) ⊆ Set.Icc (t^6) (t^4) ∧
      ∀ ρ ∈ Set.Icc (2*t^6) (t^4/2), ratio t ρ = 1

variable (A : CollisionData)

def CollisionData.zeta (A : CollisionData) (z : ℝ) := 1 - A.χ (2*z)
def allScalar {n : ℕ} (a : Spins n) := ∀ i, a i = sc
def mixedPair (a : Spins 2) := (a 0 = sc ∧ a 1 ≠ sc) ∨ (a 0 ≠ sc ∧ a 1 = sc)
def lead (i : Spins 2) : Fin 2 := if i 1 = sc ∧ i 0 ≠ sc then 1 else 0

def pairCos (p q : Shell 2) (i j : Spins 2) :=
  let n := fun k => unitDirection (rest (total p) (nullVec k)).2
  ⟪n (p (lead i)),n (q (lead j))⟫_ℝ

def pairKernel (c : Constants) (adjusted : Bool) : KernelRS 2 2 :=
  fun p q i j =>
  let ξ := c.G * invariantMass (total p) ^ 2 / c.hbar
  let b := pairCos p q i j
  let r := (1-b)/2
  let d := r*(1-r)
  let w := ξ * Real.sqrt (1-d)
  let v := d / (1-d) ^ (3/2 : ℝ)
  let z := 4*w/v
  let y := hStar*w
  let α := A.zeta (w/A.edge)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  if allScalar i ∧ allScalar j then
    ↑(α*(Real.pi*z*Q + Q^2*(loopInput ξ r A.μ A.contact).re) +
      (1-α)*Real.pi*A.u z : ℝ)
  else
    let δ := if adjusted ∧ mixedPair i ∧ mixedPair j then A.adjust ξ * A.bump b else 0
    treeEntry c p q i j / 2 * (α*Q*(A.u y/y) + (1-α)*(A.u z/z) + δ : ℝ)

def ordinaryWindow (c : Constants) (p : Shell r) (q : Shell s) : ℝ :=
  let m := invariantMass (total p)
  let z := c.vertex * m
  A.zeta (z / A.R (r+s)) * ∏ B ∈ internal (PairIndex r s),
    A.χ ((1 + Real.log (1/z)) * |squareMass (signedLegs p q) B| / m^2)

def ordinaryBlock (c : Constants) : KernelRS r s :=
  fun p q i j => ordinaryWindow A c p q * treeEntry c p q i j /
    Real.sqrt (s.factorial * r.factorial : ℝ)

def originalMark (c : Constants) (p : Shell 2) (q : Shell 3)
    (a : Fin 3) (i j : Axis) : ℝ :=
  let P := total p
  let m := invariantMass P
  let t := m / c.mass
  let k := q a
  let l := unitDirection k
  let n := unitDirection (rest P (nullVec (p 0))).2
  let B := rest P (P - nullVec k)
  let n' := unitDirection (rest B (rest P (nullVec (q (a+1))))).2
  let b := ⟪n,n'⟫_ℝ
  let r := (1-b)/2
  let d := r*(1-r)
  let tree₄ := (c.vertex*m)^2/8 * (d⁻¹-2+d)
  let ρ := -minkowski P (nullVec k) / m^2
  let diff := softSum c P n l - softSum c P n' l
  A.ceiling t * A.χ ((1-b^2)*(1+|Real.log t|)) * tree₄ *
    diff i j / ‖k‖ * A.ratio t ρ / Real.sqrt 3

def markedWindow (c : Constants) (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  let P := total p
  let m := invariantMass P
  let z := c.vertex*m
  let ρ := -minkowski P (nullVec (q a)) / m^2
  let n := fun k => rest P (nullVec k)
  let angular := fun v u => A.χ ((1+Real.log (1/z)) *
    (1 - ⟪unitDirection (n v).2,unitDirection (n u).2⟫_ℝ))
  let hard := fun v => A.χ (12 * (n v).1/m - 2)
  A.zeta (z/A.Rs) * A.χ (ρ/z^6) * A.χ (z^4/ρ) *
    (∏ i, hard (p i) * angular (q a) (p i)) *
    ∏ j ∈ Finset.univ.erase a, hard (q j) * angular (q a) (q j) * ∏ i, angular (p i) (q j)

def marked (c : Constants) (full : Bool) : KernelRS 2 3 :=
  fun p q i j => ∑ a, match j a with
    | .inr _ => 0
    | .inl (u,v) =>
      if allScalar i ∧ (∀ b, b ≠ a → j b = sc) then ↑(originalMark A c p q a u v)
      else if full then markedWindow A c p q a * treeEntry c p q i j / Real.sqrt 12 else 0

def prescribedBlock (c : Constants) (full : Bool) : ∀ r s, KernelRS r s
  | 2, 2 => pairKernel A c full
  | 2, 3 => marked A c full + if full then ordinaryBlock A c else 0
  | 3, 2 => fun p q i j => conj (marked A c full q p j i) +
      if full then ordinaryBlock A c p q i j else 0
  | _, _ => if full then ordinaryBlock A c else 0

end QG.ScalarModel
