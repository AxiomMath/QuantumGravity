import QG.ScalarModel.BlackHoles.Emission
import QG.Canonical.BlackHoles.PartnerFrame

/-! The clock coordinates are a section of the actual symmetric Fock wave on the ordered
sixteen-particle patch. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Canonical.PolygonView

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

abbrev Row := Mat3 × Space3 × ℝ × Shape41 × Space3
abbrev CarrierMomenta := Order × Space3

def flipSpatial (e : PartnerFrame.Signs) : PartnerFrame.Signs := (!e.1, e.2)

inductive Arm where
  | live (axis : Fin 2)
  | spent (axis : Fin 3) (date : Option ℕ)

def arm : ScalarModel.BH.IdleLaw.Slot → Arm
  | .resident a _ _ => .live a
  | .departed a t => .spent a t

def Row.frame (a : Row) := a.1
def Row.momentum (a : Row) := a.2.1
def Row.energy (a : Row) := a.2.2.1
def Row.shape (a : Row) := a.2.2.2.1
def Row.scalar (a : Row) := a.2.2.2.2

def scalarMeasure (odd : Bool) : Measure Space3 := if odd then volume else Measure.dirac 0

def rows (μ : Measure Mat3) (odd : Bool) : Measure Row :=
  μ.prod (volume.prod (volume.prod (volume.prod (scalarMeasure odd))))

def momenta (odd : Bool) : Measure CarrierMomenta := volume.prod (scalarMeasure odd)

def rotate (g : Mat3) (v : Space3) : Space3 := WithLp.toLp 2 (g.mulVec v)

def legs (y : Order) (a : Row) (ρ : ℝ) : Order :=
  fun j => (16:ℝ)⁻¹ • (a.momentum-a.scalar) + ρ • rotate a.frame (y j)

def height (y : Order) (a : Row) (ρ : ℝ) : ℝ := ∑ j, ‖legs y a ρ j‖

def coordinates (shape : Shape41 → Order) (scale : Row → ℝ) (a : Row) : CarrierMomenta :=
  (legs (shape a.shape) a (scale a), a.scalar)

def reflect (mirror : Shape41 → Shape41) (a : Row) : Row :=
  (a.frame,-a.momentum,a.energy,mirror a.shape,-a.scalar)

/-- The sign of the centred triple distinguishes the mirror charts. After
correcting that sign, the first leg fixes the first axis and the second fixes
the positive side of the first two axes. -/
def bodyGauge (mirror : Bool) (y : Order) : Prop :=
  let u := if mirror then -y else y
  (u 0) 1 = 0 ∧ (u 0) 2 = 0 ∧ 0 < (u 0) 0 ∧ (u 1) 2 = 0 ∧ 0 < (u 1) 1 ∧
    0 < (u 2) 2

def jacobian (shape : Shape41 → Order) (scale : Row → ℝ) (density : Shape41 → ℝ)
    (a : Row) : ℝ :=
  density a.shape * (scale a)^44 / deriv (height (shape a.shape) a) (scale a)

structure Chart (s : ScalarModel.BH.IdleLaw.Setting) (μ : Measure Mat3) (shape : Shape41 → Order) where
  domain : Bool → Set Row
  measurableDomain : ∀ odd, MeasurableSet (domain odd)
  scale : Row → ℝ
  density : Shape41 → ℝ
  patch : Set Shape41
  openPatch : IsOpen patch
  domainPatch : ∀ odd a, a ∈ domain odd → a.shape ∈ patch
  mirror : Shape41 → Shape41
  reflection : Function.Involutive mirror
  mirrorPatch : Set.MapsTo mirror patch patch
  mirrorSmooth : ∀ n : ℕ, ContDiffOn ℝ n mirror patch
  mirrorVolume : MeasurePreserving mirror (volume.restrict patch) (volume.restrict patch)
  mirroredShape : ∀ y, shape (mirror y) = -shape y
  isMirror : Shape41 → Bool
  timeMate : Shape41 → Bool
  reflectedSigns : ∀ y, isMirror (mirror y) = !isMirror y ∧ timeMate (mirror y) = !timeMate y
  oddShape : Shape41 → Bool
  reflectedOdd : ∀ y, oddShape (mirror y) = oddShape y
  armAt : Shape41 → Arm
  reflected : ∀ odd a, a ∈ domain odd →
    reflect mirror a ∈ domain odd ∧ scale (reflect mirror a) = scale a ∧ armAt (mirror a.shape) = armAt a.shape
  read : Bool → CarrierMomenta → Row
  readDomain : ∀ odd, Set.MapsTo (read odd) (coordinates shape scale '' domain odd) (domain odd)
  leftInverse : ∀ odd, Set.LeftInvOn (read odd) (coordinates shape scale) (domain odd)
  rightInverse : ∀ odd, Set.RightInvOn (read odd) (coordinates shape scale)
    (coordinates shape scale '' domain odd)
  measurable : ∀ odd, MeasurableSet (coordinates shape scale '' domain odd) ∧
    Measurable (read odd) ∧ Measurable (coordinates shape scale)
  regular : ∀ odd a, a ∈ domain odd →
    spinFrame a.frame ∧ a.energy ∈ Set.Icc (reserve s/2) (2*reserve s) ∧
    ‖a.momentum‖ ≤ r s.1^(3/4:ℝ) ∧ oddShape a.shape = odd ∧
    (if odd then ‖a.scalar‖ ∈ Set.Ioo (r s.1^(11/20:ℝ)) (2*r s.1^(11/20:ℝ)) else a.scalar = 0) ∧
    bodyGauge (isMirror a.shape) (shape a.shape) ∧ (∑ j, shape a.shape j) = 0 ∧
    (∑ j, ‖shape a.shape j‖) = 1 ∧ 0 < scale a ∧
    height (shape a.shape) a (scale a) = a.energy-‖a.scalar‖ ∧
    StrictMono (fun j => ‖legs (shape a.shape) a (scale a) j‖) ∧
    (∀ j, r s.1^(4/5:ℝ) < ‖legs (shape a.shape) a (scale a) j‖)
  changeOfVariables : ∃ δ > (0:ℝ), ∀ odd,
    (∀ a ∈ domain odd, 0 < density a.shape ∧
      δ ≤ deriv (height (shape a.shape) a) (scale a)) ∧
    Measure.map (coordinates shape scale)
      (((rows μ odd).restrict (domain odd)).withDensity (fun a => ENNReal.ofReal (jacobian shape scale density a))) =
        (momenta odd).restrict (coordinates shape scale '' domain odd)
  scalarWave : Space3 → ℝ
  scalarProfile : (∀ n : ℕ, ContDiff ℝ n scalarWave) ∧ Function.Even scalarWave ∧
    (∀ ξ η, ‖ξ‖ = ‖η‖ → scalarWave ξ = scalarWave η) ∧
    (∫ ξ, scalarWave ξ ^ 2) = 1 ∧
    tsupport scalarWave ⊆ {ξ | ‖ξ‖ ∈ Set.Ioo (r s.1^(11/20:ℝ)) (2*r s.1^(11/20:ℝ))}
  scalarSupport : ∀ a ∈ domain true, scalarWave a.scalar ≠ 0
  pole : Shape41 → Fin 16 → Space3
  reflectedPole : ∀ y j, pole (mirror y) j = pole y j ∨ pole (mirror y) j = -pole y j
  transverse : ∀ odd a, a ∈ domain odd → ∀ j,
    let k := legs (shape a.shape) a (scale a) j
    let u := rotate a.frame (pole a.shape j)
    u - (⟪k,u⟫_ℝ / ‖k‖^2) • k ≠ 0

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}

def Chart.momenta (A : Chart s μ shape) (a : Row) : CarrierMomenta := coordinates shape A.scale a

/-- Each used odd row carries the whole normalized scalar profile.
The even row has exactly the zero-momentum atom. -/
def Chart.hasScalarFiber (A : Chart s μ shape) (g : Mat3) (P : Space3) (ζ : ℝ)
    (y : Shape41) : Prop :=
  {ξ | (g,P,ζ,y,ξ) ∈ A.domain (A.oddShape y)} =
    if A.oddShape y then {ξ | A.scalarWave ξ ≠ 0} else {0}

def Chart.hasCoordinates (A : Chart s μ shape) (y : Shape41) (ζ : ℝ) : Prop :=
  ∀ P, ‖P‖ ≤ r s.1^(3/4:ℝ) → ∀ g, spinFrame g →
    A.hasScalarFiber g P ζ y

def Chart.signs (A : Chart s μ shape) (y : Shape41) : PartnerFrame.Signs :=
  (A.isMirror y, A.oddShape y)

def Chart.timeReverse (A : Chart s μ shape) (f : Shape41 → ℂ) (y : Shape41) : ℂ :=
  conj (f (A.mirror y))

def Chart.mateOrthogonal (A : Chart s μ shape) (f g : Shape41 → ℂ) : Prop :=
  let overlap := fun y => conj (f y) * A.timeReverse g y
  Integrable overlap ∧ (∫ y, overlap y) = 0

/-- Radial inversion uses the signed shapes of the forward read. The spatial
group coordinate selects the mirror patch and the scalar character selects
the scalar leg. The spent shape keeps its axis when its date is absent. -/
structure Shapes (A : Chart s μ shape) (p : Packed s) where
  live : Fin 2 → PartnerFrame.Signs → (j : Fin p.bins) → Fin (p.size j) → Shape41 → ℂ
  spent : Fin 3 → PartnerFrame.Signs → Option ℕ → Shape41 → ℂ
  liveLaw : ∀ a e j l,
    let f := live a e j l
    (∀ n : ℕ, ContDiff ℝ n f) ∧ (∫ y, ‖f y‖^2) = 1 ∧
    (∃ y, tsupport f ⊆ Metric.ball y (r s.1^(-1/2:ℝ))) ∧
    (∀ y ∈ tsupport f, A.armAt y = .live a ∧ A.signs y = e ∧ y ∈ A.patch ∧
      ∀ ζ ∈ tsupport (p.pulse j), A.hasCoordinates y ζ) ∧
    ∀ k i, (Sigma.mk j l : Σ k, Fin (p.size k)) ≠ ⟨k,i⟩ →
      Disjoint (tsupport f) (tsupport (live a e k i))
  spentLaw : ∀ a e t,
    let f := spent a e t
    (∀ n : ℕ, ContDiff ℝ n f) ∧ (∫ y, ‖f y‖^2) = 1 ∧
    (∃ y, tsupport f ⊆ Metric.ball y (r s.1^(-1/2:ℝ))) ∧
    ∀ y ∈ tsupport f, A.armAt y = .spent a t ∧ A.signs y = e ∧ y ∈ A.patch ∧
      ∀ ζ ∈ Set.Icc (reserve s/2) (2*reserve s), A.hasCoordinates y ζ
  liveMirror : ∀ a e j l y, live a (flipSpatial e) j l (A.mirror y) = live a e j l y
  spentMirror : ∀ a e t y, spent a (flipSpatial e) t (A.mirror y) = spent a e t y
  liveMateOrthogonal : ∀ a e e' j l k i,
    A.mateOrthogonal (live a e j l) (live a e' k i)
  spentMateOrthogonal : ∀ a e e' t t',
    A.mateOrthogonal (spent a e t) (spent a e' t')

def Shapes.liveWave {A : Chart s μ shape} {p : Packed s} (M : Shapes A p)
    (a : Fin 2) (e : PartnerFrame.Signs) (f : Wave) (ζ : ℝ) (y : Shape41) : ℂ :=
  ∑ j, ∑ l, waveGram (p.v j l) f * p.pulse j ζ * M.live a e j l y

def cross (u v : Space3) : Space3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def unit (u : Space3) := ‖u‖⁻¹ • u

def Chart.polarization (A : Chart s μ shape) (a : Row) (j : Fin 16) (τ : Axis × Axis) : ℝ :=
  let k := (A.momenta a).1 j
  let pole := rotate a.frame (A.pole a.shape j)
  let u := unit (pole - (⟪k,pole⟫_ℝ / ‖k‖^2) • k)
  let v := cross (unit k) u
  (u τ.1 * u τ.2 - v τ.1 * v τ.2) / Real.sqrt 2

def scalarCount (odd : Bool) : ℕ := if odd then 1 else 0

def insertMomenta (c : Constants) (odd : Bool) (p : CarrierMomenta) {n : ℕ} (k : Shell n) :
    Shell (16+scalarCount odd+n) :=
  Fin.addCases (Fin.addCases (fun j => c.length⁻¹ • p.1 j) (fun _ => c.length⁻¹ • p.2)) k

def insertSpins (odd : Bool) (τ : Fin 16 → Axis × Axis) {n : ℕ} (j : Spins n) :
    Spins (16+scalarCount odd+n) :=
  Fin.addCases (Fin.addCases (fun i => Sum.inl (τ i)) (fun _ => sc)) j

def Chart.factor (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ)
    (a : Row) : ℝ :=
  let N := 16+scalarCount odd+n
  Real.sqrt ((N.factorial : ℝ) / n.factorial * jacobian shape A.scale A.density a /
    c.length^(3*(16+scalarCount odd)))

def Chart.profile (A : Chart s μ shape) (odd : Bool) (a : Row) (τ : Fin 16 → Axis × Axis) : ℝ :=
  (∏ j, A.polarization a j (τ j)) * if odd then A.scalarWave a.scalar else 1

/-- A nonzero occupied coefficient identifies the actual high TT indices and
the optional scalar index. All other indices belong to the residual sector. -/
def Occupied (A : Chart s μ shape) (c : Constants) {n : ℕ} (k : Shell n) (j : Spins n) : Prop :=
  ∃ (ttIndex : Fin 16 ↪ Fin n) (signIndex : Option (Fin n)) (a : Row),
    a ∈ A.domain signIndex.isSome ∧
    (∀ l, j (ttIndex l) ≠ sc ∧ c.length • k (ttIndex l) = (A.momenta a).1 l) ∧
    (match signIndex with
    | none => a.scalar = 0
    | some l => j l = sc ∧ c.length • k l = a.scalar) ∧
    {l | l ∈ clockParticles c (r s.1) k j} =
      Set.range ttIndex ∪ {l | signIndex = some l}

variable {c : Constants} {x : Realized c}

/-- Both radial assignments use this one change of variables on every residual
sector. The coefficient equation uses the actual view and retains the
remaining spins and momenta. -/
structure Identifies (A : Chart s μ shape) (focus : Op x.H)
    (part : ScalarModel.BH.IdleLaw.Slot → Op x.H)
    (view : ScalarModel.BH.IdleLaw.Slot → x.H.E → Mat3 → Space3 → ℝ → Shape41 → x.H.E) : Prop where
  occupied : ∀ v n, ∀ᵐ k ∂volume, ∀ j,
    x.F.wave n (focus v) k j ≠ 0 → Occupied A c k j
  support : ∀ z v, ∀ᵐ g ∂μ, ∀ᵐ P ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    view z v g P ζ y ≠ 0 → A.armAt y = arm z ∧ A.hasScalarFiber g P ζ y
  coefficient : ∀ odd z v, ∀ᵐ a ∂(rows μ odd), a ∈ A.domain odd → A.armAt a.shape = arm z →
    ∀ n, ∀ᵐ k ∂volume, ∀ j τ,
      A.factor c odd n a • x.F.wave (16+scalarCount odd+n) (part z v)
        (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j) =
      A.profile odd a τ • x.F.wave n (view z v a.frame a.momentum a.energy a.shape) k j
  offArm : ∀ odd z v, ∀ᵐ a ∂(rows μ odd), a ∈ A.domain odd → A.armAt a.shape ≠ arm z →
    ∀ n, ∀ᵐ k ∂volume, ∀ j τ,
      x.F.wave (16+scalarCount odd+n) (part z v)
        (insertMomenta c odd (A.momenta a) k) (insertSpins odd τ j) = 0
  mateView : ∀ z v, ∀ᵐ g ∂μ, ∀ᵐ P ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
    view z (mate x v) g (-P) ζ (A.mirror y) = mate x (view z v g P ζ y)

theorem Chart.recovers (A : Chart s μ shape) {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    A.read odd (A.momenta a) = a :=
  A.leftInverse odd ha

theorem Chart.charge (A : Chart s μ shape) {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    (∑ j, ‖(A.momenta a).1 j‖) + ‖(A.momenta a).2‖ = a.energy := by
  have e := (A.regular odd a ha).2.2.2.2.2.2.2.2.2.1
  change height (shape a.shape) a (A.scale a) + ‖a.scalar‖ = a.energy
  rw [e, sub_add_cancel]

theorem Chart.momentum (A : Chart s μ shape) {odd : Bool} {a : Row} (ha : a ∈ A.domain odd) :
    (∑ j, (A.momenta a).1 j) + (A.momenta a).2 = a.momentum := by
  have closed := (A.regular odd a ha).2.2.2.2.2.2.1
  have hsum : (∑ j, rotate a.frame (shape a.shape j)) = 0 := by
    ext i
    have hz (b : Axis) : (∑ j, shape a.shape j b) = 0 := by
      simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] using
        congrArg (fun v : Space3 => v b) closed
    simp only [rotate, WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero]
  change (∑ j, legs (shape a.shape) a (A.scale a) j) + a.scalar = a.momentum
  simp only [legs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, hsum, smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

end QG.Canonical.PolygonView
