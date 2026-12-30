import QG.ScalarModel.CollisionLaw

/-! Radial principal values in the rest coordinates of Volume I. The momentum arguments of
`transform` are in invariant packet coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Canonical.LogMass
open QG.ScalarModel

structure Cutoff where
  massUnit : ℝ
  massUnit_pos : 0 < massUnit
  value : ℝ → ℝ
  smooth : ∀ d : ℕ, ContDiff ℝ d value
  even : Function.Even value
  support : tsupport value ⊆ Set.Ioo (-1) 1
  near_zero : ∀ᶠ t in 𝓝 (0 : ℝ), value t = 1

def WidthValid : Option ℝ → Prop
  | some w => 0 < w ∧ w ≤ 1
  | none => True

/-- `none` selects the symmetric, mass-dependent star width. -/
def effectiveWidth (width : Option ℝ) (x y : ℝ) : ℝ :=
  match width with
  | some w => w
  | none => min 1 (Real.exp ((x + y) / 4))

def kernel (ϑ : Cutoff) (width : Option ℝ) (x y : ℝ) : ℝ :=
  ϑ.value ((x - y) / effectiveWidth width x y) / (Real.pi * (x - y))

theorem kernel_skew (ϑ : Cutoff) (width : Option ℝ) (x y : ℝ) :
    kernel ϑ width y x = -kernel ϑ width x y := by
  have hw : effectiveWidth width y x = effectiveWidth width x y := by
    cases width <;> simp [effectiveWidth, add_comm]
  rw [kernel, kernel, hw, show y - x = -(x - y) by ring,
    neg_div, ϑ.even, mul_neg, div_neg]

def restShape {n : ℕ} (p : Shell n) : Shell n :=
  fun j => (invariantMass (total p))⁻¹ • (rest (total p) (nullVec (p j))).2

def logCoordinate (ϑ : Cutoff) (P : Four) : ℝ :=
  Real.log (invariantMass P / ϑ.massUnit)

def massAt (ϑ : Cutoff) (y : ℝ) : ℝ := ϑ.massUnit * Real.exp y

/-- Reconstruct the total four-momentum at fixed spatial momentum. -/
def momentumAt (ϑ : Cutoff) (P : Space3) (y : ℝ) : Four :=
  (Real.sqrt (‖P‖ ^ 2 + massAt ϑ y ^ 2), P)

def shellAt {n : ℕ} (q : Shell n) (m : ℝ) (P : Four) : Shell n :=
  fun j => (boostTo P (m • nullVec (q j))).2

/-- Phase-space scaling and the Jacobian from energy to log mass. -/
def halfDensity (n : ℕ) (m E : ℝ) : ℝ :=
  m ^ (n - 2) * Real.sqrt (m ^ 2 / ((2 * Real.pi) ^ 4 * E))

/-- The spatial representative of the transported null screen, using the same projection
and outgoing representative as `screenMap`. -/
def screenTransport (B : Four → Four) (p : Space3) (a : Axis) : Space3 :=
  let v := axis a - (p a / ‖p‖ ^ 2) • p
  let b := B (0, v)
  let k := B (nullVec p)
  b.2 - (b.1 / k.1) • k.2

def componentTransport (B : Four → Four) (p : Space3) : Component → Component → ℂ
  | .inr _, .inr _ => 1
  | .inl (a, b), .inl (i, j) =>
      (screenTransport B p a i * screenTransport B p b j : ℝ)
  | _, _ => 0

def transport {n : ℕ} (B : Four → Four) (p : Shell n)
    (v : Spins n → ℂ) (i : Spins n) : ℂ :=
  ∑ j : Spins n, (∏ l, componentTransport B (p l) (j l) (i l)) * v j

/-- Convert the input at log mass `y` to a half density in the common rest screen. -/
def restWave {n : ℕ} (ϑ : Cutoff) (P : Space3) (q : Shell n)
    (u : Sector n) (y : ℝ) (i : Spins n) : ℂ :=
  let Py := momentumAt ϑ P y
  let py := shellAt q (massAt ϑ y) Py
  (halfDensity n (massAt ϑ y) Py.1 : ℂ) * transport (rest Py) py (u py) i

def radialIntegrand {n : ℕ} (ϑ : Cutoff) (width : Option ℝ) (u : Sector n)
    (p : Shell n) (i : Spins n) (y : ℝ) : ℂ :=
  let P := total p
  (kernel ϑ width (logCoordinate ϑ P) y : ℂ) * restWave ϑ P.2 (restShape p) u y i

def excision (x ε : ℝ) : Set ℝ := {y | ε < |x - y|}

/-- Integrate in the common rest screen, return to the output screen, and
undo the half density at the output log mass. -/
def truncated {n : ℕ} (ϑ : Cutoff) (width : Option ℝ) (ε : ℝ) (u : Sector n) : Sector n :=
  fun p i =>
    if 2 ≤ n ∧ massShell p then
      let P := total p
      let q := restShape p
      let x := logCoordinate ϑ P
      let a := fun j => ∫ y in excision x ε, radialIntegrand ϑ width u p j y
      transport (boostTo P) q a i / (halfDensity n (invariantMass P) P.1 : ℂ)
    else 0

/-- The radial principal value, with zero on counts zero and one and on
the exceptional mass-shell strata. `HasPrincipalValue` specifies where the
Lebesgue integrals and the limit exist. -/
def transform (ϑ : Cutoff) (width : Option ℝ) {n : ℕ} (u : Sector n) : Sector n :=
  fun p i =>
    if 2 ≤ n ∧ massShell p then
      limUnder (𝓝[>] (0 : ℝ)) (fun ε => truncated ϑ width ε u p i)
    else 0

theorem transform_small (ϑ : Cutoff) (width : Option ℝ) {n : ℕ} (h : n < 2)
    (u : Sector n) : transform ϑ width u = 0 := by
  funext p i
  simp [transform, not_le.mpr h]

/-- On ordered physical inputs the excised integrals and the principal
value are required almost everywhere in Cartesian coordinates. The inner
integral is with respect to Lebesgue measure in the log-mass variable. -/
def HasPrincipalValue (c : Constants) (ϑ : Cutoff) (width : Option ℝ) {n : ℕ}
    (u : Sector n) : Prop :=
  ∀ᵐ k ∂volume,
    let p : Shell n := c.hbar • k
    (2 ≤ n ∧ massShell p → ∀ ε > (0 : ℝ), ∀ i,
      IntegrableOn (radialIntegrand ϑ width u p i) (excision (logCoordinate ϑ (total p)) ε)) ∧
    ∀ i, Tendsto (fun ε => truncated ϑ width ε u p i) (𝓝[>] 0) (𝓝 (transform ϑ width u p i))

/-- A bounded realization of the same principal value at every occupation.
The limit premise also applies to ordered active packets, without a symmetry requirement. -/
structure Carrier {c : Constants} (x : Realized c) (ϑ : Cutoff) (width : ℕ → Option ℝ) where
  op : Op x.H
  widthValid : ∀ n, WidthValid (width n)
  principalValue : ∀ n (u : Sector n), Ordered (cartesian c u) →
    HasPrincipalValue c ϑ (width n) u
  wave : ∀ n v, x.F.wave n (op v) =ᵐ[volume]
    cartesian c (transform ϑ (width n) (invariant c (x.F.wave n v)))

theorem Carrier.wave_small {c : Constants} {x : Realized c} {ϑ : Cutoff}
    {width : ℕ → Option ℝ} (T : Carrier x ϑ width) {n : ℕ} (h : n < 2) (v : x.H.E) :
    x.F.wave n (T.op v) =ᵐ[volume] 0 := by
  have hw := T.wave n v
  rw [transform_small ϑ (width n) h] at hw
  refine hw.trans (Eventually.of_forall fun k => ?_)
  funext i
  simp [cartesian]

theorem Carrier.op_unique {c : Constants} {x : Realized c} {ϑ : Cutoff}
    {width : ℕ → Option ℝ} (T S : Carrier x ϑ width) : T.op = S.op := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro z
  apply (x.F.inner z (T.op v)).unique
  refine (x.F.inner z (S.op v)).congr_fun fun n => ?_
  have h := (S.wave n v).trans (T.wave n v).symm
  unfold sectorInner
  exact integral_congr_ae (h.mono fun k hk => by dsimp only; rw [hk])

/-- An explicit analytic supplier for a common bound over all width policies. -/
def UniformCarriers {c : Constants} (x : Realized c) (ϑ : Cutoff) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ width : ℕ → Option ℝ, (∀ n, WidthValid (width n)) →
    ∃ T : Carrier x ϑ width, ‖T.op‖ ≤ C

end QG.Canonical.LogMass
