import QG.Canonical.RadialDelay

/-! The upper-cell exchange and the two protected frame ranges. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.CellFrame
open QG.ScalarModel RadialDelay

variable {c : Constants}

def IsProjection {H : Hilbert} (P : Op H) : Prop := IsSelfAdjoint P ∧ P * P = P

def numberAt (x : Realized c) (n : ℕ) : Op x.H := x.F.number.P {(n : ℝ)}

def massCut (x : Realized c) (m : ℝ) : Op x.H :=
  x.F.charge.P {p | m ≤ invariantMass p / c.mass}

def upperCut (x : Realized c) (b : ℝ) : Op x.H :=
  x.F.energy.P {e | b ≤ e / c.mass}

def countCut (x : Realized c) (M : UpperMesh) (j : ℕ) : Op x.H :=
  x.F.number.P (Set.Icc 4 ((1 + M.edge (j+1)) ^ 12))

def spatiallyEquivariant (x : Realized c) (T : Op x.H) : Prop :=
  (∀ B : Set Space3, MeasurableSet B → Commute T (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
  (∀ A : Lorentz, A.L (1, 0) = (1, 0) → Commute T (unitaryOp (x.F.boost A))) ∧
  Commute T (unitaryOp x.θ.boundary.symmetry.sign) ∧
  ∀ v, T (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (T v)

/-- Fix physical spatial momentum and use the first `n` wave vectors as
coordinates, with the last one determined by momentum conservation. -/
def atSpatial (c : Constants) (P : Space3) {n : ℕ} (q : Shell n) : Shell (n+1) :=
  Fin.lastCases (c.hbar⁻¹ • P - ∑ i, q i) q

abbrev Fibre := ∀ n : ℕ, Shell n → Spins (n+1) → ℂ

def fibreWave (x : Realized c) (v : x.H.E) (P : Space3) : Fibre :=
  fun n q s => x.F.wave (n+1) v (atSpatial c P q) s

def fibrePair (a b : Fibre) (n : ℕ) : ℂ := ∫ q, ∑ s, conj (a n q s) * b n q s

def fibreInner (a b : Fibre) : ℂ := ∑' n, fibrePair a b n

/-- Finite rank is imposed separately at each spatial momentum and cell. -/
structure FibreFrame (c : Constants) (M : UpperMesh) where
  rank : ℕ → Space3 → ℕ
  column : ∀ j P, Fin (rank j P) → Fibre
  orthonormal : ∀ j, ∀ᵐ P ∂volume, ∀ a b : Fin (rank j P),
    fibreInner (column j P a) (column j P b) = if a = b then 1 else 0
  squareIntegrable : ∀ j, ∀ᵐ P ∂volume, ∀ a : Fin (rank j P),
    (∀ n s, MemLp (fun q => column j P a n q s) 2 volume) ∧
      Summable (fun n => fibrePair (column j P a) (column j P a) n)
  cellSupport : ∀ j, ∀ᵐ P ∂volume, ∀ a : Fin (rank j P), ∀ n,
    ∀ᵐ q ∂volume, energy c (atSpatial c P q) ∉ M.cell j → column j P a n q = 0

/-- The compressed projector is the actual orthonormal span in the Cartesian
Fock fibre. Lebesgue measure in the remaining wave vectors is used throughout. -/
def FibreFrame.projects (A : FibreFrame c M) (x : Realized c) (Q : Op x.H) : Prop :=
  ∀ j v, ∀ᵐ P ∂volume, ∀ n, ∀ᵐ q ∂volume, ∀ s,
    fibreWave x (cellProjection x M j (Q v)) P n q s =
      ∑ a : Fin (A.rank j P), fibreInner (A.column j P a) (fibreWave x v P) *
        A.column j P a n q s

def velocityMeasure : Measure Space3 :=
  volume.withDensity fun u => ENNReal.ofReal ((Real.sqrt (1 + ‖u‖ ^ 2))⁻¹)

structure AnnularProfile where
  χ : ℝ → ℝ
  smooth : ∀ d : ℕ, ContDiff ℝ d χ
  dyadicSupport : tsupport χ ⊆ Set.Ioo (1/2) 2
  firstLayer : ℕ
  firstLayer_pos : 0 < firstLayer
  squares : ∀ E ≥ (2 : ℝ)^(firstLayer+1),
    (∑' i : ℕ, (if firstLayer ≤ i then χ (E / (2 : ℝ)^i) else 0)^2) = 1
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  annular : ∀ i, 0 < lower i ∧ lower i < upper i ∧ upper i < Real.exp (-(2 : ℝ)^i)
  disjoint : Pairwise fun i j => Disjoint (Set.Ioo (lower i) (upper i)) (Set.Ioo (lower j) (upper j))
  wave : ℕ → Space3 → ℝ
  regular : ∀ i, MemLp (wave i) 2 velocityMeasure
  unit : ∀ i, (∫ u, wave i u ^ 2 ∂velocityMeasure) = 1
  radial : ∀ i u v, ‖u‖ = ‖v‖ → wave i u = wave i v
  support : ∀ i u, wave i u ≠ 0 → ‖u‖ ∈ Set.Ioo (lower i) (upper i)

def AnnularProfile.atEnergy (W : AnnularProfile) (E : ℝ) (u : Space3) : ℝ :=
  ∑' i : ℕ, if W.firstLayer ≤ i then W.χ (E / (2 : ℝ)^i) * W.wave i u else 0

def velocityFour (u : Space3) : Four := (Real.sqrt (1 + ‖u‖ ^ 2), u)

/-- The free three-leg chart and the injection from its normalized annular section. -/
structure Injection (x : Realized c) (massFloor high : ℝ) where
  profile : AnnularProfile
  starts : (2 : ℝ)^(profile.firstLayer+1) ≤ high
  chart : x.H.E →L[ℂ] Lp x.H.E 2 velocityMeasure
  chartNorm : ∀ v, ‖chart v‖ = ‖numberAt x 3 (massCut x massFloor v)‖
  chartRange : ∀ f : Lp x.H.E 2 velocityMeasure,
    (∀ᵐ u ∂velocityMeasure, massCut x massFloor (f u) = f u) ↔ ∃ v, chart v = f
  chartCharge : ∀ B, MeasurableSet B → ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.F.charge.P B v) u = x.F.charge.P B (chart v u)
  chartBoost : ∀ A : Lorentz, ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.F.boost A v) u = x.F.boost A (chart v (A.L.symm (velocityFour u)).2)
  chartParity : ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.θ.boundary.symmetry.sign v) u = x.θ.boundary.symmetry.sign (chart v u)
  chartReversal : ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (x.θ.boundary.symmetry.mate v) u = x.θ.boundary.symmetry.mate (chart v (-u))
  map : Op x.H
  metric : map.adjoint * map = massCut x massFloor * upperCut x high
  three : numberAt x 3 * map = map
  charge : ∀ A, MeasurableSet A → Commute map (x.F.charge.P A)
  equivariant : spatiallyEquivariant x map
  weightBorel : ∀ u, IsBoundedBorel (fun e => (profile.atEnergy (e / c.mass) u : ℂ))
  weighted : ∀ v, ∀ᵐ u ∂velocityMeasure,
    chart (map v) u = x.F.energy.bounded (fun e => (profile.atEnergy (e / c.mass) u : ℂ))
      (massCut x massFloor (upperCut x high v))

def allScalar : Spins 2 := fun _ => sc

def scalarWave (f : Shell 2 → ℝ) : Sector 2 :=
  fun k s => if s = allScalar then (f k : ℂ) else 0

structure Reference (x : Realized c) (M : UpperMesh) (massFloor high : ℝ) where
  profile : Shell 2 → ℝ
  smooth : ∀ d : ℕ, ContDiff ℝ d profile
  compact : HasCompactSupport profile
  nonneg : ∀ k, 0 ≤ profile k
  annulus : Set ℝ
  annular : ∃ a b : ℝ, 0 < a ∧ a < b ∧ annulus = Set.Icc a b
  angleMargin : ℝ
  angle : angleMargin ∈ Set.Ioo 0 1
  support : ∀ k, profile k ≠ 0 →
    (∀ i, ‖k i‖ ∈ annulus) ∧
    energy c k ∈ Set.Ioo M.B (min massFloor high) ∧
    ⟪k 0, k 1⟫_ℝ / (‖k 0‖ * ‖k 1‖) ∈ Set.Icc (-1 + angleMargin) (1 - angleMargin)
  exchange : ∀ σ : Equiv.Perm (Fin 2), ∀ k, profile (k ∘ σ) = profile k
  reversed : ∀ k, profile (-k) = profile k
  rotations : ∀ A : Lorentz, A.L (1, 0) = (1, 0) →
    ∀ k, profile (fun i => (A.L (nullVec (k i))).2) = profile k
  normalized : (∫ k, profile k ^ 2) = 1
  vec : x.H.E
  occupied : numberAt x 2 vec = vec
  wave : x.F.wave 2 vec =ᵐ[volume] scalarWave profile
  aperture : ℝ
  aperture_pos : 0 < aperture
  contrast : ∀ k, profile k ≠ 0 → ∀ y : Four, ‖y‖ < aperture →
    1 - Real.cos (⟪k 0 + k 1, y.2⟫_ℝ - (‖k 0‖ + ‖k 1‖) * y.1) ≤ angleMargin / 8

def cellProfile (c : Constants) (M : UpperMesh) (f : Shell 2 → ℝ) (j : ℕ)
    (P : Space3) (q : Shell 1) : ℝ :=
  let k := atSpatial c P q
  if energy c k ∈ M.cell j then f k else 0

/-- Orthogonal projection onto the reference in one spatial fibre and cell.
The numerator and squared norm are evaluated in the same fibre measure. -/
def referenceSpan (c : Constants) (M : UpperMesh) (f : Shell 2 → ℝ) (j : ℕ)
    (P : Space3) (u : Sector 2) (q : Shell 1) (s : Spins 2) : ℂ :=
  let φ := cellProfile c M f j P
  if s = allScalar then (φ q : ℂ) *
    (∫ r, (φ r : ℂ) * u (atSpatial c P r) allScalar) / (∫ r, φ r ^ 2 : ℝ)
  else 0

def decaysOnFree (x : Realized c) (Q : Op x.H) : Prop :=
  ∀ (out : Bool) (v : x.H.E),
    Tendsto (fun t => Q (x.F.free t v)) (if out then atTop else atBot) (𝓝 0)

structure Data (x : Realized c) (M : UpperMesh) (X : Op x.H) where
  massFloor : ℝ
  high : ℝ
  massAboveThreshold : M.B < massFloor
  highAboveThreshold : M.B < high
  injection : Injection x massFloor high
  reference : Reference x M massFloor high
  Qa : Op x.H
  Pa : Op x.H
  Pb : Op x.H
  swap : Unitary x.H x.H
  sourceProjection : IsProjection Qa
  activeProjection : IsProjection Pa
  pairProjection : IsProjection Pb
  subprojection : X * Qa = Qa ∧ Qa * X = Qa
  sourceMass : massCut x massFloor * Qa = Qa
  sourceHigh : upperCut x high * Qa = Qa
  sourceCount : ∀ j, countCut x M j * (cellProjection x M j * Qa) = cellProjection x M j * Qa
  sourceEquivariant : spatiallyEquivariant x Qa
  activeRange : Pa = injection.map * Qa * injection.map.adjoint
  activeCount : numberAt x 3 * Pa = Pa
  pairCount : numberAt x 2 * Pb = Pb
  pairAboveThreshold : upperCut x M.B * Pb = Pb
  pairEquivariant : spatiallyEquivariant x Pb
  pairContains : Pb reference.vec = reference.vec
  sourceFrame : FibreFrame c M
  activeFrame : FibreFrame c M
  sourceFibres : sourceFrame.projects x Qa
  activeFibres : activeFrame.projects x Pa
  pairFibres : ∀ j v, ∀ᵐ P ∂volume, ∀ᵐ q ∂volume, ∀ s,
    x.F.wave 2 (cellProjection x M j (Pb v)) (atSpatial c P q) s =
      referenceSpan c M reference.profile j P (x.F.wave 2 v) q s
  orthogonal : Qa * Pa = 0 ∧ Pa * Qa = 0
  orthogonalPair : Qa * Pb = 0 ∧ Pa * Pb = 0
  cells : ∀ j, let P := cellProjection x M j
    Commute Qa P ∧ Commute Pa P ∧ Commute Pb P ∧ Commute (unitaryOp swap) P
  exchange : unitaryOp swap =
    injection.map * Qa + injection.map.adjoint * Pa + (1 - Qa - Pa)
  symmetric : x.θ.boundary.symmetry.equivariant swap
  sourceDecay : decaysOnFree x Qa
  activeDecay : decaysOnFree x Pa
  pairDecay : decaysOnFree x Pb

abbrev Data.Jw {x : Realized c} {M : UpperMesh} {X : Op x.H} (A : Data x M X) : Op x.H :=
  A.injection.map

variable {x : Realized c} {M : UpperMesh} {X : Op x.H} (A : Data x M X)

theorem Data.swap_apply (v : x.H.E) : A.swap v =
    A.Jw (A.Qa v) + A.Jw.adjoint (A.Pa v) + (v - A.Qa v - A.Pa v) := by
  have h := congrArg (fun T : Op x.H => T v) A.exchange
  simpa [unitaryOp] using h

theorem Data.swap_source (v : x.H.E) : A.swap (A.Qa v) = A.Jw (A.Qa v) := by
  have hq : A.Qa (A.Qa v) = A.Qa v := congrArg (fun T : Op x.H => T v) A.sourceProjection.2
  have hp : A.Pa (A.Qa v) = 0 := congrArg (fun T : Op x.H => T v) A.orthogonal.2
  simp [A.swap_apply, hq, hp]

theorem Data.swap_active (v : x.H.E) : A.swap (A.Pa v) = A.Jw.adjoint (A.Pa v) := by
  have hp : A.Pa (A.Pa v) = A.Pa v := congrArg (fun T : Op x.H => T v) A.activeProjection.2
  have hq : A.Qa (A.Pa v) = 0 := congrArg (fun T : Op x.H => T v) A.orthogonal.1
  simp [A.swap_apply, hq, hp]

private theorem Data.source_metric : A.Jw.adjoint * A.Jw * A.Qa = A.Qa := by
  change (A.injection.map.adjoint * A.injection.map) * A.Qa = A.Qa
  rw [A.injection.metric, mul_assoc, A.sourceHigh, A.sourceMass]

theorem Data.adjoint_active : A.Jw.adjoint * A.Pa = A.Qa * A.Jw.adjoint := by
  calc
    _ = A.Jw.adjoint * (A.Jw * A.Qa * A.Jw.adjoint) :=
      congrArg (A.Jw.adjoint * ·) A.activeRange
    _ = (A.Jw.adjoint * A.Jw * A.Qa) * A.Jw.adjoint := by simp only [mul_assoc]
    _ = _ := by rw [A.source_metric]

theorem Data.image_source : A.Pa * (A.Jw * A.Qa) = A.Jw * A.Qa := by
  calc
    _ = (A.Jw * A.Qa * A.Jw.adjoint) * (A.Jw * A.Qa) :=
      congrArg (· * (A.Jw * A.Qa)) A.activeRange
    _ = A.Jw * (A.Qa * (A.Jw.adjoint * A.Jw * A.Qa)) := by simp only [mul_assoc]
    _ = _ := by rw [A.source_metric, A.sourceProjection.2]

theorem Data.swap_inverse_active (v : x.H.E) :
    A.swap.symm (A.Pa v) = A.Jw.adjoint (A.Pa v) := by
  apply A.swap.symm_apply_eq.mpr
  symm
  calc
    A.swap (A.Jw.adjoint (A.Pa v)) = A.swap (A.Qa (A.Jw.adjoint v)) :=
      congrArg (fun T : Op x.H => A.swap (T v)) A.adjoint_active
    _ = A.Jw (A.Qa (A.Jw.adjoint v)) := A.swap_source _
    _ = A.Pa v := (congrArg (fun T : Op x.H => T v) A.activeRange).symm

theorem Data.swap_inverse_source (v : x.H.E) : A.swap.symm (A.Qa v) = A.Jw (A.Qa v) := by
  apply A.swap.symm_apply_eq.mpr
  symm
  have hi : A.Pa (A.Jw (A.Qa v)) = A.Jw (A.Qa v) :=
    congrArg (fun T : Op x.H => T v) A.image_source
  calc
    A.swap (A.Jw (A.Qa v)) = A.swap (A.Pa (A.Jw (A.Qa v))) := congrArg A.swap hi.symm
    _ = A.Jw.adjoint (A.Pa (A.Jw (A.Qa v))) := A.swap_active _
    _ = A.Qa v := (congrArg A.Jw.adjoint hi).trans (congrArg (fun T : Op x.H => T v) A.source_metric)

theorem Data.swap_complement {v : x.H.E} (ha : A.Qa v = 0) (hb : A.Pa v = 0) :
    A.swap v = v := by simp [A.swap_apply, ha, hb]

theorem Data.swap_inverse_complement {v : x.H.E} (ha : A.Qa v = 0) (hb : A.Pa v = 0) :
    A.swap.symm v = v :=
  A.swap.symm_apply_eq.mpr (A.swap_complement ha hb).symm

theorem Data.swap_pair (v : x.H.E) : A.swap (A.Pb v) = A.Pb v :=
  A.swap_complement (congrArg (fun T : Op x.H => T v) A.orthogonalPair.1)
    (congrArg (fun T : Op x.H => T v) A.orthogonalPair.2)

theorem Data.swap_reference : A.swap A.reference.vec = A.reference.vec := by
  simpa [A.pairContains] using A.swap_pair A.reference.vec

theorem Data.swap_freeDifference (out : Bool) (v : x.H.E) :
    Tendsto (fun t => A.swap (x.F.free t v) - x.F.free t v)
      (if out then atTop else atBot) (𝓝 0) := by
  have hq := A.sourceDecay out v
  have hp := A.activeDecay out v
  have hj := (A.Jw.continuous.tendsto 0).comp hq
  have hk := (A.Jw.adjoint.continuous.tendsto 0).comp hp
  have h : Tendsto (fun t => A.Jw (A.Qa (x.F.free t v)) + A.Jw.adjoint (A.Pa (x.F.free t v)) -
      A.Qa (x.F.free t v) - A.Pa (x.F.free t v)) (if out then atTop else atBot) (𝓝 0) := by
    simpa using (((hj.add hk).sub hq).sub hp)
  convert h using 1
  funext t
  rw [A.swap_apply]
  abel

end QG.Canonical.CellFrame
