import QG.ScalarModel.BlackHoles.LightClock

/-! Volume IV · The weak exterior and measured nulls. All lengths and times here are in
Planck units. The state for the spatial inversion is the stopped inverse applied to the
actual orbit of the original launch. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Canonical.OpticalGeometry

open ScalarModel ScalarModel.BH

structure Rows where
  outward : ℝ
  inward : ℝ
  transverse : ℝ
  mixed : ℝ

/-- A momentum-cut annihilation row, from sector `n+1` into sector `n`.
The common time-derivative phase drops out of the quadratic readings. -/
def band (c : Constants) (N : ℕ) : Set Space3 :=
  {z | frequency c z ∈ Set.Icc ((N+1 : ℝ)⁻¹) (N+1)}

def rowKernel {c : Constants} (x : Realized c) (v : x.H.E) (y : Space3)
    (a : Component) (weight : Space3 → ℝ) (n : ℕ) (k : Shell n) (j : Spins n) (z : Space3) :=
  ((c.length/(2*Real.pi))^(3/2:ℝ) * Real.sqrt (frequency c z / 2) * weight z : ℝ) *
    cis (c.length * ⟪z,y⟫_ℝ) * x.F.wave (n+1) v (Fin.cons z k) (Fin.cons a j)

def row {c : Constants} (x : Realized c) (v : x.H.E) (N : ℕ) (y : Space3)
    (a : Component) (weight : Space3 → ℝ) (n : ℕ) : Sector n := fun k j =>
  Real.sqrt (n+1 : ℝ) * ∫ z in band c N, rowKernel x v y a weight n k j z

def rowSquare {c : Constants} (x : Realized c) (v : x.H.E) (N : ℕ) (y : Space3)
    (weight : Space3 → ℝ) :=
  ∑ a : Component, ∑' n : ℕ,
    (sectorInner (row x v N y a weight n) (row x v N y a weight n)).re

def radialWeight (e z : Space3) := ⟪e,z⟫_ℝ / ‖z‖

def weights (e : Angle) : List (Space3 → ℝ) :=
  [fun z => (1+radialWeight e z)/Real.sqrt 2, fun z => (1-radialWeight e z)/Real.sqrt 2,
    fun _ => 1] ++ List.ofFn (fun j : Axis => fun z =>
      z j / ‖z‖ - (e : Space3) j * radialWeight e z)

def CutDomain {c : Constants} (x : Realized c) (v : x.H.E) (N : ℕ) (r : ℝ) : Prop :=
  (∀ᵐ e : Angle ∂solid, ∀ h ∈ weights e, ∀ a : Component,
    let y := r • (e : Space3)
    (∀ n, (∀ᵐ k ∂volume, ∀ j, IntegrableOn (rowKernel x v y a h n k j) (band c N)) ∧
      ∀ j, MemLp (fun k => row x v N y a h n k j) 2 volume) ∧
    Summable (fun n => (sectorInner (row x v N y a h n) (row x v N y a h n)).re)) ∧
  ∀ j : Fin (3 + Fintype.card Axis), Integrable
    (fun e : Angle => rowSquare x v N (r • (e : Space3)) ((weights e)[j.val]!)) solid

/-- The normal-ordered half square of `(P-Q)/√2` or `(P+Q)/√2`
and the sum of the two tangential half squares, integrated in solid angle.
Number bilinears implement the common-phase average before subtraction. -/
def cutRows {c : Constants} (x : Realized c) (v blank : x.H.E) (N : ℕ) (r : ℝ) : Rows :=
  let read := fun (e : Angle) weight => r^2 *
    (rowSquare x v N (r • (e : Space3)) weight -
      rowSquare x blank N (r • (e : Space3)) weight)
  let radial := fun (s : ℝ) => ∫ e : Angle,
    read e (fun z => (1+s*radialWeight e z)/Real.sqrt 2) ∂solid
  let transverse := ∫ e : Angle, ∑ j : Axis,
    read e (fun z => z j / ‖z‖ - (e : Space3) j * radialWeight e z) ∂solid
  let momentum := ∫ e : Angle, read e (fun _ => 1) ∂solid
  ⟨radial 1, radial (-1), transverse, momentum-(radial 1+radial (-1))/2⟩

def ReadRows {c : Constants} {x : Realized c} (f : Factors x) (v : x.H.E)
    (t r : ℝ) (u : Rows) : Prop :=
  let source := f.stopped.symm (elapsed x t v)
  let blank := f.stopped.symm (elapsed x t x.o)
  let read := fun N => cutRows x source blank N r
  (∀ N, CutDomain x source N r ∧ CutDomain x blank N r) ∧
  Tendsto (fun N => (read N).outward) atTop (𝓝 u.outward) ∧
  Tendsto (fun N => (read N).inward) atTop (𝓝 u.inward) ∧
  Tendsto (fun N => (read N).transverse) atTop (𝓝 u.transverse) ∧
  Tendsto (fun N => (read N).mixed) atTop (𝓝 u.mixed)

def endMass {c : Constants} {x : Realized c} (v : x.H.E) :=
  (∫ q, q.1 ∂x.C.charge.law v) / c.mass

structure Geometry where
  ψ : Radial
  lapse : Radial
  shift : Radial
  momentum : Radial

def Geometry.area (G : Geometry) : Radial := fun p => p.2 * G.ψ p ^ 2
def Geometry.conformalMass (G : Geometry) : Radial := fun p => -2 * p.2 ^ 2 * dr G.ψ p
def Geometry.spatialSlope (G : Geometry) : Radial := fun p => 1+2*p.2*dr G.ψ p/G.ψ p
def Geometry.normalSlope (G : Geometry) : Radial := fun p => -G.momentum p / (G.area p)^2
def Geometry.hawking (G : Geometry) : Radial := fun p =>
  G.area p / 2 * (1 + (G.normalSlope p)^2 - (G.spatialSlope p)^2)

def Geometry.metric (G : Geometry) : Base := fun p =>
  let b := G.shift p
  let q := G.ψ p ^ 4
  !![-(G.lapse p)^2+q*b^2, q*b; q*b, q]

def Geometry.gain (G : Geometry) (p : Plane) (s : ℝ) :=
  G.ψ p ^ 2 / (G.spatialSlope p + s * G.normalSlope p)

def Geometry.momentumRow (G : Geometry) (u : Plane → Rows) (inner : ℝ) (p : Plane) :=
  if p.2 < inner then -(u p).outward + (u p).inward
  else -G.gain p 1 * (u p).outward + G.gain p (-1) * (u p).inward

def Geometry.lapseFlux (G : Geometry) : Radial := fun p =>
  (G.area p)^2 * (G.ψ p)^(-2:ℤ) * dr G.lapse p

def dates (R gap : ℝ) := Set.Icc (gap/2*R^3) (3*R^(13/4:ℝ))

/-- Spatial constraint, maximal lapse and shift with the actual regular
momentum integral below the calibration radius. The ADM condition uses
the original pulse's conserved charge. -/
def Constrained {c : Constants} {x : Realized c} (f : Factors x) (v : x.H.E)
    (R gap inner bound : ℝ) (G : Geometry) (u : Plane → Rows) : Prop :=
  Integrable Prod.fst (x.C.charge.law v) ∧ 0 < inner ∧ inner ≤ R^(7/4:ℝ) ∧
  ∀ t ∈ dates R gap,
    (∀ r > 0, ReadRows f v t r (u (t,r))) ∧
    Tendsto (fun r => G.ψ (t,r)) atTop (𝓝 1) ∧
    Tendsto (fun r => G.conformalMass (t,r)) atTop (𝓝 (endMass v)) ∧
    Tendsto (fun r => G.lapse (t,r)) atTop (𝓝 1) ∧
    Tendsto (fun r => G.shift (t,r)) atTop (𝓝 0) ∧
    G.lapseFlux (t,R^(7/4:ℝ)) = G.conformalMass (t,R^(7/4:ℝ)) ∧
    ∀ r ≥ inner, let p := (t,r)
      let jp := fun a => a * G.momentumRow u inner (t,a)
      let A := G.gain p 1 * (u p).outward
      let B := G.gain p (-1) * (u p).inward
      let T := G.gain p 0 * (u p).transverse
      let C := Real.sqrt (G.gain p 1 * G.gain p (-1)) * (u p).mixed
      let P := G.ψ p ^ 4 * ((A+B)/2+C)
      let Q := (G.ψ p)^(-4:ℤ) * ((A+B)/2-C+T)
      (∀ n : ℕ, ContDiffAt ℝ n G.ψ p ∧ ContDiffAt ℝ n G.lapse p ∧
        ContDiffAt ℝ n G.shift p) ∧
      0 < G.ψ p ∧ 0 < G.lapse p ∧ |G.normalSlope p| < G.spatialSlope p ∧
      max |G.conformalMass p| (|G.momentum p|/r) ≤ bound*R ∧
      IntervalIntegrable jp volume 0 r ∧ G.momentum p = (∫ a in 0..r, jp a) ∧
      dr G.conformalMass p = 3 * (G.momentum p)^2 / (2*r^4*(G.ψ p)^7) +
        (G.ψ p)^(-7:ℤ) * P + G.ψ p * Q ∧
      (G.ψ p)^(-2:ℤ) * dr G.lapseFlux p =
        (6*(G.normalSlope p)^2 + 4*(G.area p)^2*(G.ψ p)^(-12:ℤ)*P/r^2) * G.lapse p ∧
      dr (fun q => G.shift q/q.2) p = 3*G.lapse p*G.normalSlope p/(G.area p*r)

def Geometry.outgoing (G : Geometry) (p : Plane) := G.lapse p / G.ψ p ^ 2 - G.shift p

theorem Geometry.outgoingNull (G : Geometry) (p : Plane) (ψ : G.ψ p ≠ 0)
    (speed : G.outgoing p ≠ 0) : sqLength (G.metric p) ((G.outgoing p)⁻¹,1) = 0 := by
  have lapse : G.lapse p = G.ψ p ^ 2 * (G.outgoing p + G.shift p) := by
    rw [Geometry.outgoing, sub_add_cancel]
    field_simp [ψ]
  simp [Geometry.metric, sqLength, asDuo, Null.dot2, lapse]
  field_simp [speed]
  ring

/-- The same outgoing solutions extend backwards and forwards from the
anchor across the tested radial interval. Strict order is uniqueness of
these solutions as the retarded mark changes. -/
def Rays (G : Geometry) (R gap anchor : ℝ) (marks : Set ℝ) (τ : ℝ → ℝ → ℝ) : Prop :=
  anchor ∈ rayRegion R ∧
  (∀ w ∈ marks, τ w anchor = w+anchor ∧ ∀ r ∈ rayRegion R,
    let p := (τ w r,r)
    τ w r ∈ dates R gap ∧ 0 < G.outgoing p ∧
      HasDerivAt (τ w) (G.outgoing p)⁻¹ r) ∧
  ∀ r ∈ rayRegion R, StrictMonoOn (fun w => τ w r) marks

theorem Rays.restrict {G : Geometry} {R gap anchor : ℝ} {marks reads : Set ℝ}
    {τ : ℝ → ℝ → ℝ} (h : Rays G R gap anchor marks τ) (subset : reads ⊆ marks) :
    Rays G R gap anchor reads τ :=
  ⟨h.1, fun w hw => h.2.1 w (subset hw), fun r hr => (h.2.2 r hr).mono subset⟩

theorem Rays.nullTangent {c : Constants} {x : Realized c} {f : Factors x} {v : x.H.E}
    {G : Geometry} {u : Plane → Rows} {R gap anchor inner bound : ℝ} {marks : Set ℝ}
    {τ : ℝ → ℝ → ℝ} (h : Rays G R gap anchor marks τ)
    (geometry : Constrained f v R gap inner bound G u)
    {w r : ℝ} (hw : w ∈ marks) (hr : r ∈ rayRegion R) :
    0 < deriv (τ w) r ∧ sqLength (G.metric (τ w r,r)) (deriv (τ w) r,1) = 0 := by
  obtain ⟨date, speed, equation⟩ := (h.2.1 w hw).2 r hr
  obtain ⟨_, _, _, _, _, _, exterior⟩ := geometry.2.2.2 _ date
  have psi := (exterior r (geometry.2.2.1.trans hr.1)).2.1
  rw [equation.deriv]
  exact ⟨inv_pos.mpr speed, G.outgoingNull _ (ne_of_gt psi) (ne_of_gt speed)⟩

def Hits (R : ℝ) (marks : Set ℝ) (τ : ℝ → ℝ → ℝ) (t : ℝ) (endpoint : ℝ → ℝ) : Prop :=
  ∀ w ∈ marks, endpoint w ∈ rayRegion R ∧ τ w (endpoint w) = t

theorem hitOrder {G : Geometry} {R gap anchor t : ℝ} {marks : Set ℝ}
    {τ : ℝ → ℝ → ℝ} {endpoint : ℝ → ℝ} (rays : Rays G R gap anchor marks τ)
    (hits : Hits R marks τ t endpoint) : AntitoneOn endpoint marks := by
  intro w₁ h₁ w₂ h₂ hw
  obtain rfl | hw := eq_or_lt_of_le hw
  · exact le_rfl
  have increasing : StrictMonoOn (τ w₂) (rayRegion R) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro r hr
      exact ((rays.2.1 w₂ h₂).2 r hr).2.2.continuousAt.continuousWithinAt
    · intro r hr
      have h := (rays.2.1 w₂ h₂).2 r (interior_subset hr)
      rw [h.2.2.deriv]
      exact inv_pos.mpr h.2.1
  by_contra! fail
  have h := rays.2.2 (endpoint w₁) (hits w₁ h₁).1 h₁ h₂ hw
  have h' := increasing (hits w₁ h₁).1 (hits w₂ h₂).1 fail
  exact (lt_irrefl t) (by simpa only [(hits w₁ h₁).2, (hits w₂ h₂).2] using h.trans h')

def AreaTest (G : Geometry) (R ε ret : ℝ) (τ : ℝ → ℝ) : Prop :=
  let crosses := fun r => G.area (τ r,r) = R^(25/8:ℝ)
  (∃ r ∈ rayRegion R, crosses r) ∧
  ∀ r ∈ rayRegion R, crosses r → |G.hawking (τ r,r)-ret| ≤ R^(-9/8+ε)

end QG.Canonical.OpticalGeometry
