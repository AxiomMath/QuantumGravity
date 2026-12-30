import QG.ScalarModel.BlackHoles.LaunchPair
import QG.Canonical.BlackHoles.GraphDetectors
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Incoming scalar variations with the end clock held fixed, and finite radial squeezes in
the launch Fock coordinates. See `sp:IV:collapse:eq:line`, `sp:IV:collapse:eq:metricvar`,
`sp:IV:collapse:eq:graphvar`, `sp:IV:collapse:eq:isovar` and `sp:IV:collapse:eq:input`. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical Matrix.Norms.Frobenius

namespace QG.Canonical.BH
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

def RadialAmplitude (f : Amp) : Prop :=
  Amplitude f ∧ ∃ u : ℝ → ℂ,
    f =ᵐ[volume] fun k => Sum.elim (fun _ => 0) (fun _ => u ‖k‖)

def incomingBand : Set ℝ := Set.Ioi 0

def lineAmplitude (h : ℝ → ℝ) : Wave :=
  fun k => Real.sqrt (2*k) * transform1 h (-k)

def linePair (f h : Wave) : ℂ := ∫ k in incomingBand, conj (f k) * h k

def lineL2 (f : Wave) := MemLp f 2 (volume.restrict incomingBand)

variable {P : ScalarModel.BH.Shape} {δ : ℝ} {g : Geometry P δ}

/-- The same advanced chart and the exterior on and outside the launch graph. -/
def launchWedge (D : Surface g) : Set Plane :=
  {p ∈ g.patch | p.1 ≤ 0 ∨ ∃ ρ > 0, (D.vr ρ).1 = p.1 ∧ (D.vr ρ).2 ≤ p.2}

def incidentMassVariation (P : ScalarModel.BH.Shape) (δ : ℝ) (h : ℝ → ℝ) (v : ℝ) :=
  2 * ∫ t in Set.Iic v, deriv (incoming P δ) t * deriv h t

def radialMetric (B m : Radial) (p v u : Plane) :=
  B p * (v.1*u.2 + v.2*u.1 - 2*speed B m p*v.1*u.1)

def radialNormalRate (B m : Radial) (p e n e' : Plane) :=
  let d := fun v u w => fderiv ℝ (fun y => radialMetric B m y u w) p v
  radialMetric B m p n e' + d e e n - d n e e / 2

/-- Linearized characteristic equations on the launch wedge at fixed
advanced coordinates. The initial perturbation is a reflected incoming
wave with vanishing metric variation in the flat past. -/
structure IncidentFields (D : Surface g) (h : ℝ → ℝ) where
  b : Radial
  m : Radial
  Q : Radial
  smooth : ∀ j : ℕ, ContDiffOn ℝ j b (launchWedge D) ∧
    ContDiffOn ℝ j m (launchWedge D) ∧ ContDiffOn ℝ j Q (launchWedge D)
  past : ∀ p ∈ launchWedge D, p.1 ≤ 0 →
    b p = 0 ∧ m p = 0 ∧ Q p = h p.1 - h (p.1-2*p.2)
  equations : ∀ p ∈ launchWedge D,
    let E := Set.Ioi p.2
    let L := fun r => lField g.Q (p.1,r)
    let Y := fun r => lField Q (p.1,r)
    let dK := b p * g.m p + g.B p * m p
    let dF := (1-2*g.m p/p.2) * b p - 2*g.B p*m p/p.2
    IntegrableOn (fun r => dr Q (p.1,r)) E ∧
    IntegrableOn (fun r => L r * Y r / r) E ∧
    IntegrableOn (fun r => b (p.1,r)*L r^2 + 2*g.B (p.1,r)*L r*Y r) E ∧
    Q p = h p.1 - (∫ r in E, dr Q (p.1,r)) ∧
    b p = -2*g.B p*(∫ r in E, L r * Y r / r) ∧
    dK = incidentMassVariation P δ h p.1 -
      (∫ r in E, b (p.1,r)*L r^2 + 2*g.B (p.1,r)*L r*Y r)/2 ∧
    transport g.B g.m (dr Q) p + (dF/2)*dr (dr g.Q) p =
      -(dK*lField g.Q p + g.B p*g.m p*lField Q p)/p.2^2

/-- First variation in isotropic chart coordinates. The varying mass
coefficient in the end logarithm keeps the physical end date fixed. -/
structure IncidentGraph {D : Surface g} {h : ℝ → ℝ} (F : IncidentFields D h) where
  point : ℝ → Plane
  outward : ℝ → Plane
  normal : ℝ → Plane
  join : ℝ
  radius : ℝ
  smooth : ∀ j : ℕ, ContDiffOn ℝ j point (Set.Ioi 0) ∧
    ContDiffOn ℝ j outward (Set.Ioi 0) ∧ ContDiffOn ℝ j normal (Set.Ioi 0)
  core : ∀ ρ ∈ Set.Ioo 0 D.joinR,
    let r := ρ * (radius*D.joinR-D.s*join)/D.joinR^2
    point ρ = (r-radius,r)
  equations : ∀ ρ > 0,
    let p := fun t => D.vr ρ + t • point ρ
    let e := fun t => D.e ρ + t • outward ρ
    let n := fun t => D.n ρ + t • normal ρ
    let B := fun (t : ℝ) => g.B + t • F.b
    let m := fun (t : ℝ) => g.m + t • F.m
    HasDerivAt (fun t => radialMetric (B t) (m t) (p t) (e t) (e t)) 0 0 ∧
    HasDerivAt (fun t => radialMetric (B t) (m t) (p t) (n t) (n t)) 0 0 ∧
    HasDerivAt (fun t => radialMetric (B t) (m t) (p t) (e t) (n t)) 0 0 ∧
    HasDerivAt (fun t => ((p t).2/ρ) • e t) (deriv point ρ) 0 ∧
    HasDerivAt (fun t =>
      radialNormalRate (B t) (m t) (p t) (e t) (n t)
        ((ρ/(p t).2) • (deriv D.e ρ + t • deriv outward ρ)) -
        2*(n t).2/(p t).2) 0 0
  endRadius : Tendsto (fun ρ => ρ*(point ρ).2/(D.vr ρ).2^2) atTop (𝓝 0)
  endDate : Tendsto (fun ρ =>
    let r := (D.vr ρ).2
    let μ := 2 * ∫ v, deriv (incoming P δ) v * deriv h v
    (point ρ).1 - (point ρ).2 - 2*μ*Real.log (r/2) - 2*(point ρ).2/r) atTop (𝓝 0)

def incidentTrace {D : Surface g} {h : ℝ → ℝ} {F : IncidentFields D h}
    (G : IncidentGraph F) (f : Amp) : Prop :=
  ∀ x : Space3, 0 < ‖x‖ →
    let ρ := ‖x‖
    let p := fun (t : ℝ) => D.vr ρ + t • G.point ρ
    let n := fun (t : ℝ) => D.n ρ + t • G.normal ρ
    let φ := fun (t : ℝ) (q : Plane) => (g.Q q + t*F.Q q)/(Real.sqrt (4*Real.pi)*q.2)
    HasDerivAt (fun t => φ t (p t)) (position (toEnergy units f) sc x) 0 ∧
    HasDerivAt (fun t => ((p t).2/ρ)^3 * fderiv ℝ (φ t) (p t) (n t))
      (velocity (toEnergy units f) sc x) 0

/-- IV's bounded map from the affine incident line to the radial cut
space. The smooth compact incident class fixes the map on a dense set. -/
structure IncidentMap (D : Surface g) where
  forward : Wave → Amp
  inverse : Amp → Wave
  bounds : ∃ C > (0:ℝ),
    (∀ f, lineL2 f → RadialAmplitude (forward f) ∧
      normAmp (forward f) ≤ C * Real.sqrt (linePair f f).re) ∧
    ∀ a, RadialAmplitude a → lineL2 (inverse a) ∧
      Real.sqrt (linePair (inverse a) (inverse a)).re ≤ C * normAmp a
  linear : ∀ f h, lineL2 f → lineL2 h → ∀ s : ℝ,
    forward (s • f + h) =ᵐ[volume] s • forward f + forward h
  inverseLeft : ∀ f, lineL2 f → inverse (forward f) =ᵐ[volume.restrict incomingBand] f
  inverseRight : ∀ f, RadialAmplitude f → forward (inverse f) =ᵐ[volume] f
  symplectic : ∀ f h, lineL2 f → lineL2 h →
    (pairAmp (forward f) (forward h)).im = (linePair f h).im
  incoming : ∀ h : ℝ → ℝ, HasCompactSupport h → (∀ j : ℕ, ContDiff ℝ j h) →
    ∃ (F : IncidentFields D h) (G : IncidentGraph F),
      incidentTrace G (forward (lineAmplitude h))

/-- A single ordered orthonormal radial basis gives nested projections. -/
structure RadialBasis where
  axis : ℕ → Amp
  radial : ∀ i, RadialAmplitude (axis i)
  annular : ∀ i, Annular (axis i)
  gram : ∀ i j, pairAmp (axis i) (axis j) = if i = j then 1 else 0
  dense : ∀ f, RadialAmplitude f → L2Limit atTop
    (fun n => ∑ j : Fin n, pairAmp (axis j) f • axis j) f

def RadialBasis.realAxis (E : RadialBasis) {n : ℕ} (j : Fin n × Bool) : Amp :=
  if j.2 then Complex.I • E.axis j.1 else E.axis j.1

def RadialBasis.compression (E : RadialBasis) (B : Amp → Amp) (n : ℕ) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  fun i j => (pairAmp (E.realAxis i) (B (E.realAxis j))).re

/-- exp(±Pₙ B Pₙ) is the matrix exponential on the real basis of the
complex radial span, with identity action on its orthogonal complement. -/
def RadialBasis.finiteExp (E : RadialBasis) (B : Amp → Amp) (n : ℕ) (t : ℝ)
    (f : Amp) : Amp :=
  let M := NormedSpace.exp (t • E.compression B n) - 1
  let z := fun j : Fin n × Bool => (pairAmp (E.realAxis j) f).re
  f + ∑ j : Fin n × Bool, (M.mulVec z j) • E.realAxis j

variable {c : Constants} (x : Realized c)

/-- A finite implementation is specified by its action on all ordinary
Weyl operators. This includes identity on every complementary mode. -/
structure RadialSqueezes where
  space : RadialBasis
  generator : Amp → Amp
  bounded : BoundedReal generator
  radial : ∀ f, RadialAmplitude f → RadialAmplitude (generator f)
  infinitesimal : ∀ f h, RadialAmplitude f → RadialAmplitude h →
    (pairAmp (generator f) h + pairAmp f (generator h)).im = 0
  inverse : Amp → Amp
  inverseLimit : ∀ f, Amplitude f → L2Limit atTop
    (fun n => space.finiteExp generator n (-1) f) (inverse f)
  implement : ℕ → Unitary x.H x.H
  weyl : ∀ n f, Amplitude f → ∀ v, (implement n).symm (x.F.D f (implement n v)) =
    x.F.D (space.finiteExp generator n (-1) f) v

/-- For incident data the compressed generator is the logarithm of the
positive polar part. Its inverse exponential gives the covariance of
the prescribed inverse characteristic map. -/
structure IncidentSqueeze (D : Surface g) extends RadialSqueezes x where
  incident : IncidentMap D
  symmetric : ∀ f h, RadialAmplitude f → RadialAmplitude h →
    (pairAmp (generator f) h).re = (pairAmp f (generator h)).re
  antiComplex : ∀ f, RadialAmplitude f →
    generator (Complex.I • f) =ᵐ[volume] -Complex.I • generator f
  covariance : ∀ f h, RadialAmplitude f → RadialAmplitude h →
    (pairAmp (inverse f) (inverse h)).re =
      (linePair (incident.inverse f) (incident.inverse h)).re

/-- The separate inertial-core preparation of Volume IV, `sp:IV:collapse:th:corenoise`
(ii). The generator multiplies the real configuration and momentum by reciprocal logarithms
before the same finite implementation. -/
structure CoreSqueeze (D : Surface g) extends RadialSqueezes x where
  cutoff : ℝ → ℝ
  smooth : ∀ j : ℕ, ContDiff ℝ j cutoff
  inner : ∀ ρ ∈ Set.Icc 0 D.joinR, D.s*ρ/D.joinR ≤ D.s - 1 →
    cutoff ρ = Real.log (D.s/D.joinR)
  outer : ∃ ρ₀ < D.joinR, ∀ ρ ≥ ρ₀, cutoff ρ = 0
  slots : ∀ f, RadialAmplitude f → Annular f → ∀ r : Space3,
    position (toEnergy units (generator f)) sc r =
      -cutoff ‖r‖ * position (toEnergy units f) sc r ∧
    velocity (toEnergy units (generator f)) sc r =
      cutoff ‖r‖ * velocity (toEnergy units f) sc r

/-- Dilate the finite squeeze to the same length used for the classical
displacement. Both preparations use the physical ground and load. -/
def RadialSqueezes.ground {x : Realized c} (S : RadialSqueezes x) (L : ℝ) (n : ℕ) : x.H.E :=
  x.J (x.F.scaling L (S.implement n ((x.F.scaling L).symm (x.J.symm x.o))))

def RadialSqueezes.prepare {x : Realized c} (S : RadialSqueezes x) (L : ℝ)
    (load : Unitary x.H x.H) (n : ℕ) : x.H.E :=
  load (S.ground L n)

/-- At a fixed detector design the finite squeeze exhausts the inverse
covariance on the returned real rows, uniformly over its bounded dates. -/
def RadialSqueezes.exhausts {x : Realized c} {n : ℕ} (S : RadialSqueezes x)
    (row : ℝ → Fin n → Bool → Amp) (D : ℝ) (order : ℝ → ℕ) : Prop :=
  (∀ a ∈ Set.Icc (-D) D, ∀ i b, RadialAmplitude (row a i b)) ∧
    ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ a ∈ Set.Icc (-D) D, ∀ i b,
      normAmp (S.space.finiteExp S.generator (order R) (-1) (row a i b) -
        S.inverse (row a i b)) ≤ ε

/-- The assigned field identification transports the physical ground
to the ordinary cut vacuum. -/
theorem assignedCutGround {x : Realized c} {f : Factors x} (h : Assigned x f) :
    x.J.symm x.o = x.F.o := by
  have fixed (U : Unitary x.H x.H)
      (hU : U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding,
        f.clockRotation, f.occupied, f.emission]) : U x.F.o = x.F.o :=
    (f.symmetries U hU).1
  have particle := fixed f.particle (by simp)
  have regular := fixed f.regular (by simp)
  have placement := fixed f.placement (by simp)
  have binding := fixed f.binding (by simp)
  have clock := fixed f.clockRotation (by simp)
  have occupied := fixed f.occupied (by simp)
  have emission := fixed f.emission (by simp)
  have clockInv : f.clockRotation.symm x.F.o = x.F.o :=
    f.clockRotation.symm_apply_eq.mpr clock.symm
  apply x.J.symm_apply_eq.mpr
  change x.C.D.S.vacuum = x.J x.F.o
  rw [x.Q.vacuum, h.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply, occupied, clockInv,
    binding, placement, regular, particle, emission]

/-- The centre uses the isotropic radius of the same event where the
areal radius and retarded date agree. -/
def throughAt (D : Surface g) (ray : ℝ → ℝ → ℝ) (T ρ : ℝ) : Prop :=
  0 < ρ ∧ let p := D.vr ρ
          0 < p.1 ∧ p.2 = T ∧ ray T p.1 = T

def lateCalibrates {x : Realized c} {w : Field x} {n : ℕ} (B : Bank n) (H : Harmonics)
    (D : Surface g) (d : Windowed) (ρ W R ε : ℝ) (M : OscFrame w (Fin n)) : Prop :=
  GraphDetectors.Calibrates M (length c R) ε (fun i => rawAxis D H d W (ρ+1) (B.channel i) (B.f i))

def lateRead {x : Realized c} {w : Field x} {n : ℕ} (B : Bank n) (D : Surface g)
    (M : OscFrame w (Fin n)) (law : Law) (v : x.H.E) (start duration R ε : ℝ) : Prop :=
  radiationRead B M law (runAt x (length c R) D.τ start) v duration ε

/-- The bare increasing-duration supplement concerns the two-time
normal and anomalous entries with the same unloaded control. -/
def lateMoments {x : Realized c} {w : Field x} {n : ℕ} (B : Bank n) (D : Surface g)
    (M : OscFrame w (Fin n)) (law : Law) (v : x.H.E) (start duration R ε : ℝ) : Prop :=
  let I := Set.Icc (-duration) duration
  let U := runAt x (length c R) D.τ start
  ∃ (y : ∀ a ∈ I, Centred M (U a) v) (o : ∀ a ∈ I, Centred M (U a) x.o),
    ∀ a ha b hb i j,
      let A := y a ha
      let Z := y b hb
      let P := o a ha
      let Q := o b hb
      ‖⟪A.create i,Z.b j⟫_ℂ‖ ≤ ε ∧
      ‖⟪A.b i,Z.b j⟫_ℂ - ⟪P.b i,Q.b j⟫_ℂ - normal B law a b i j‖ ≤ ε

theorem lateMoments_of_lateRead {x : Realized c} {w : Field x} {n : ℕ} {B : Bank n} {D : Surface g}
    {M : OscFrame w (Fin n)} {law : Law} {v : x.H.E} {start duration R ε : ℝ}
    (h : lateRead B D M law v start duration R ε) :
    lateMoments B D M law v start duration R ε := by
  obtain ⟨y, o, _, moments⟩ := h
  exact ⟨y, o, moments⟩

end QG.Canonical.BH
