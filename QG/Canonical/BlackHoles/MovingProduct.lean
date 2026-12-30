import QG.Canonical.BlackHoles.BindingRanges
import QG.Canonical.BlackHoles.Capture
import QG.Canonical.BlackHoles.ReserveFibre

/-! The recoiling moving product uses the same coefficient spaces on the whole old clock
range, the physical release and the powered input. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace Classical ComplexConjugate

namespace QG.Canonical.MovingProduct
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.ReserveFibre

variable {c : Constants} {x : Realized c} {f : Factors x}
variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

/-- Both clock directions use the same uniform mesh of the stored frequency. -/
structure Cell where
  dyad : ℕ
  positive : Bool
  parity : Bool
  index : ℕ

def edge (a : Cell) (i : ℕ) : ℝ :=
  min (21*r a.dyad/10) (r a.dyad/5 + i*(r a.dyad)^(-2:ℝ))

def Cell.mate (a : Cell) : Cell := {a with positive := !a.positive}

def Cell.band (a : Cell) := Set.Ico (edge a a.index) (edge a (a.index+1))

def Cell.mid (a : Cell) := (edge a a.index + edge a (a.index+1))/2

def Cell.scaleIndex (a : Cell) : ℕ := ⌈(a.mid)^(1/4:ℝ)-1/2⌉₊

def Cell.scale (a : Cell) : ℝ := BindingRanges.scale a.scaleIndex

def Cell.hardCount (a : Cell) : ℕ := if a.parity then 8 else 9

def Cell.phase (a : Cell) (b d : ℝ) : ℂ :=
  cis ((if a.positive then b else -b) * d^2/2)

theorem Cell.phase_mate (a : Cell) (b d : ℝ) :
    a.mate.phase b d = conj (a.phase b d) := by
  have h (s : ℝ) : conj (cis s) = cis (-s) := by
    simp [cis, ← Complex.exp_conj]
  simp only [Cell.phase, h]
  cases ha : a.positive <;> simp [Cell.mate, ha, neg_mul, neg_div]

/-- The independent momentum is dual to the centre \(X\). These cuts are
made at that momentum, before subtracting the added digit and markers. -/
def Cell.enlarged (a : Cell) (d : ℝ) (P : Space3) (n : ℕ) (k : Shell n)
    (c : Constants) : Prop :=
  let R := r a.dyad
  let Pₒ := Body.momentum c k
  d ∈ Set.Ioo (R/4) (3*R) ∧ |d-a.mid| ≤ R^(-1/4:ℝ)+R^(-2:ℝ) ∧
    ‖P+Pₒ‖ ≤ R/1000 ∧ ‖Pₒ‖ ≤ R/1000 ∧ Body.energy c k ≤ R/5 ∧
    (n : ℝ) ≤ R^3 ∧ ∀ i,
      frequency c (k i) ∈ Body.low a.scale ∧
      R * frequency c (k i) ∈ plateau R 16

def Cell.good (a : Cell) (d η : ℝ) : Prop :=
  η ∈ a.band ∧ ReleasedColumn.workingFrequencies a.dyad d η

/-- Digit, quotient, rotation type and magnetic index. -/
abbrev Internal := ℕ × ℕ × ℕ × ℕ

def Internal.allowed (N : ℕ) (i : Internal) : Prop :=
  i.1 < N ∧ i.2.2.2 < 2*i.2.2.1+1

abbrev Raw (n : ℕ) := (ℝ × Space3) → Sector n

/-- All the internal coordinates use counting measure. The raw functions are
on the whole travelling symmetric Fock space over each fixed hard energy
and centre momentum. -/
def Admissible (a : Cell) (c : Constants) (first N : ℕ)
    (g : ∀ n, Internal → Raw n) : Prop :=
  (∀ n i, ¬ i.allowed N → g n i = 0) ∧
  (∀ n i, ∀ᵐ z : ℝ × Space3 ∂volume,
    SymmetricSector (g n i z) ∧
      ∀ᵐ k ∂volume, ¬ (first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z.1 z.2 n k c) → g n i z k = 0) ∧
  (∀ n i σ, MemLp (fun z : (ℝ × Space3) × Shell n => g n i z.1 z.2 σ) 2 volume) ∧
  Summable (fun q : ℕ × Internal =>
    ∫ z : (ℝ × Space3) × Shell q.1, ∑ σ, ‖g q.1 q.2 z.1 z.2 σ‖^2)

structure ProductCoordinates (x : Realized c) (first : ℕ) (a : Cell) where
  H : Hilbert
  internal : Hilbert
  digits : ℕ
  nonemptyDigits : 0 < digits
  complement : Hilbert
  split : Split x.H complement internal
  basis : HilbertBasis {i : Internal // i.allowed digits} ℂ complement.E
  fibre : H.E →ₗ[ℂ] (ℝ → Space3 → internal.E)
  coefficient : ∀ n, internal.E →ₗ[ℂ] (Internal → Sector n)
  onPair : ∀ n t u, ∀ᵐ k ∂volume, ∀ i σ, coefficient n (split.pair t u) i k σ =
    if hi : i.allowed digits then x.F.wave n t k σ * ⟪basis ⟨i, hi⟩, u⟫_ℂ else 0
  internalNorm : ∀ u, HasSum (fun q : ℕ × Internal =>
    ∫ k : Shell q.1, ∑ σ, ‖coefficient q.1 u q.2 k σ‖^2) (‖u‖^2)
  admissible : ∀ v, Admissible a c first digits (fun n i z => coefficient n (fibre v z.1 z.2) i)
  full : ∀ g, Admissible a c first digits g → ∃ v, ∀ n i σ,
    (fun z : (ℝ × Space3) × Shell n => coefficient n (fibre v z.1.1 z.1.2) i z.2 σ)
      =ᵐ[volume] (fun z => g n i z.1 z.2 σ)
  norm : ∀ v, HasSum (fun q : ℕ × Internal =>
    ∫ z : (ℝ × Space3) × Shell q.1,
      ∑ σ, ‖coefficient q.1 (fibre v z.1.1 z.1.2) q.2 z.2 σ‖^2) (‖v‖^2)

def hardShape {a : Cell} (w : Shell a.hardCount) : Prop :=
  (∑ i, w i) = 0 ∧ (∑ i, ‖w i‖) = 1 ∧
  Pairwise (fun i j => ‖w i‖ ≠ ‖w j‖) ∧
  ∃ i : Fin 4 → Fin a.hardCount, Function.Injective i ∧ AffineIndependent ℝ (w ∘ i)

def Sections {n l : ℕ} (a : Cell) (k : Shell l)
    (parts : (Fin n ⊕ Fin a.hardCount ⊕ Fin (l-n-a.hardCount)) ≃ Fin l) :=
  (k ∘ parts ∘ Sum.inl,
   k ∘ parts ∘ Sum.inr ∘ Sum.inl,
   k ∘ parts ∘ Sum.inr ∘ Sum.inr)

/-- The hard energy and centre momentum admitted by the cell, before
choosing a travelling vector. -/
def Cell.fibreDomain (a : Cell) (first : ℕ) (d : ℝ) (P : Space3) : Prop :=
  first ≤ a.scaleIndex ∧ a.band.Nonempty ∧
    d ∈ Set.Ioo (r a.dyad/4) (3*r a.dyad) ∧
    |d-a.mid| ≤ (r a.dyad)^(-1/4:ℝ)+(r a.dyad)^(-2:ℝ) ∧ ‖P‖ ≤ r a.dyad/500

theorem Cell.fibreDomain_of_enlarged {a : Cell} {first n : ℕ} {d : ℝ} {P : Space3}
    {k : Shell n} (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (h : a.enlarged d P n k c) : a.fibreDomain first d P := by
  have hp : ‖P‖ ≤ ‖P + Body.momentum c k‖ + ‖Body.momentum c k‖ := by
    simpa using norm_sub_le (P + Body.momentum c k) (Body.momentum c k)
  exact ⟨hfirst, hband, h.1, h.2.1, by linarith [h.2.2.1, h.2.2.2.1]⟩

/-- Isometries of the full fibres before the joint support cut. The output
coefficients are in the hard disintegration with the same travelling Fock
coordinates on every complementary section. -/
structure FibreEmbedding {first : ℕ} {a : Cell} (X : ProductCoordinates x first a)
    (D : HardMeasure c a.hardCount) (d : ℝ) (P : Space3) where
  remaining : Hilbert
  target : Hilbert
  split : Split x.H remaining target
  remainingRead : remaining.E →ₗᵢ[ℂ] Lp ℂ 2 (D.recoiling d P)
  read : target.E →ₗᵢ[ℂ] Lp ℂ 2 (occupationMeasure.prod (D.recoiling d P))
  complement : Iso X.complement remaining
  transfer : Iso X.internal target
  onPair : ∀ t u, transfer (X.split.pair t u) = split.pair t (complement u)
  readPair : ∀ t u, ∀ᵐ z : ReserveFibre.Occupation × (Shell a.hardCount × ReserveFibre.Occupation)
      ∂occupationMeasure.prod (D.recoiling d P),
    read (split.pair t u) z = x.F.wave z.1.1 t z.1.2.1 z.1.2.2 * remainingRead u z.2

theorem FibreEmbedding.intertwines {first : ℕ} {a : Cell} {X : ProductCoordinates x first a}
    {D : HardMeasure c a.hardCount} {d : ℝ} {P : Space3}
    (K : FibreEmbedding X D d P) (U : Op x.H) :
    (K.split.left.pull U).comp K.transfer.toContinuousLinearMap =
      K.transfer.toContinuousLinearMap.comp (X.split.left.pull U) := by
  apply ContinuousLinearMap.ext_on X.split.full
  rintro _ ⟨t, u, rfl⟩
  change K.split.left.pull U (K.transfer (X.split.pair t u)) =
    K.transfer (X.split.left.pull U (X.split.pair t u))
  rw [K.onPair, K.split.first, X.split.first, K.onPair]

theorem FibreEmbedding.travelCompression {first : ℕ} {a : Cell} {X : ProductCoordinates x first a}
    {D : HardMeasure c a.hardCount} {d : ℝ} {P : Space3}
    (K : FibreEmbedding X D d P) (U : Op x.H) (u v : X.internal.E) :
    ⟪K.transfer u, K.split.left.pull U (K.transfer v)⟫_ℂ =
      ⟪u, X.split.left.pull U v⟫_ℂ := by
  have h := congrArg (fun q : Between X.internal K.target => q v) (K.intertwines U)
  change K.split.left.pull U (K.transfer v) = K.transfer (X.split.left.pull U v) at h
  rw [h, K.transfer.inner_map_map]

/-- Test travelling matrix elements with two independent complementary
vectors, including the off-diagonal travelling matrix units. -/
theorem FibreEmbedding.travelMatrix {first : ℕ} {a : Cell} {X : ProductCoordinates x first a}
    {D : HardMeasure c a.hardCount} {d : ℝ} {P : Space3}
    (K : FibreEmbedding X D d P) (U : Op x.H) (t s : x.H.E) (u v : X.complement.E) :
    ⟪K.transfer (X.split.pair t u), K.split.left.pull U (K.transfer (X.split.pair s v))⟫_ℂ =
      ⟪t,U s⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [K.onPair, K.onPair, K.split.first, K.split.inner, K.complement.inner_map_map]

/-- Physical embedding of the admitted direct integral. At fixed hard
energy and centre momentum, the filling, shape and spin act on the
complement. The only multiplier at the final physical read is the fixed
symmetrization of the three blocks. -/
structure Row (M : Body.Assignment f p) (a : Cell) (C τ : ℝ) where
  product : ProductCoordinates x M.first a
  attach : Iso product.H x.H
  hardMeasure : HardMeasure c a.hardCount
  fibreEmbedding : ∀ d P, a.fibreDomain M.first d P → FibreEmbedding product hardMeasure d P
  fill : ∀ l, ℕ → Sector l
  hard : ℕ → ℕ → ℕ → Shell a.hardCount → ℂ
  hardRotate : ∀ (g : ReserveFibre.Rotation) q J m k, m < 2*J+1 →
    hard q J m (fun j => g.momentum (k j)) = ∑ n : Fin (2*J+1),
      (if a.positive then spinEntry g J m n else conj (spinEntry g J m n)) * hard q J n k
  filling : ∀ l i, ∀ᵐ k ∂volume, ∀ σ, fill l i k σ ≠ 0 →
    let D := Body.bandSum c k (Body.filling a.scale)
    let primary := {h | Body.marker a.scale true h ≠ 0}
    let secondary := {h | Body.secondMarker a.scale h}
    |D-(a.mid/Body.kappa p true)^(8/3:ℝ)/a.scale| ≤ a.scale^(-1+2*τ:ℝ) ∧
      ‖BodyPlacement.bandMomentum c k (Body.filling a.scale)‖ ≤ a.scale^(-1+2*τ:ℝ) ∧
      ‖BodyPlacement.bandMomentum c k primary‖ ≤ a.scale^(-1+τ:ℝ) ∧
      ‖BodyPlacement.bandMomentum c k secondary‖ ≤ a.scale^(-1+τ:ℝ) ∧
      ‖Body.momentum c k‖ ≤ C*a.scale^(-1+2*τ:ℝ) ∧
      |Body.charge p true (a.scale * D) - a.mid| ≤ C*a.scale^(-5/3+2*τ:ℝ) ∧
      Even (Finset.univ.filter (fun j => σ j = sc)).card ∧
      ∀ j, frequency c (k j) ∈ Body.filling a.scale ∪ primary ∪ secondary
  complementRead : ∀ d P (hz : a.fibreDomain M.first d P) i,
    ∀ᵐ q : Shell a.hardCount × ReserveFibre.Occupation ∂hardMeasure.recoiling d P,
      let K := fibreEmbedding d P hz
      let j := i.1
      K.remainingRead (K.complement (product.basis i)) q =
        if hardShape (a := a) (BindingRanges.shape q.1) ∧
            (∀ s, frequency c (q.1 s) / d ∈ Set.Ioo (1/10 : ℝ) (15/100)) ∧
            ‖Body.momentum c q.1‖ < d/100 then
          (hardMeasure.halfDensity q.1 : ℂ) * fill q.2.1 j.1 q.2.2.1 q.2.2.2 *
            hard j.2.1 j.2.2.1 j.2.2.2 (BindingRanges.shape q.1)
        else 0
  support : ∀ l v, ∀ᵐ k ∂volume, ∀ σ, x.F.wave l (attach v) k σ ≠ 0 →
    ∃ n, ∃ parts : (Fin n ⊕ Fin a.hardCount ⊕ Fin (l-n-a.hardCount)) ≃ Fin l,
      let T := Sections a k parts
      let d := Body.energy c T.2.1
      let P := Body.momentum c T.2.1 + Body.momentum c T.2.2
      a.enlarged d P n T.1 c ∧
        Body.bandSum c k (Body.low a.scale) = Body.energy c T.1 ∧
        Body.bandSum c k (Body.hardBand a.scale) = d ∧
        Body.momentum c k = P + Body.momentum c T.1 ∧
        (∀ i, σ (parts (Sum.inr (Sum.inl i))) = sc ∧
          frequency c (T.2.1 i) / d ∈ Set.Ioo (1/10 : ℝ) (15/100) ∧
          frequency c (T.2.1 i) ∈ Body.hardBand a.scale ∧
          frequency c (T.2.1 i) ∉ Body.low a.scale) ∧
        hardShape (a := a) (BindingRanges.shape T.2.1) ∧
        (∀ i, frequency c (T.2.2 i) ∉ Body.low a.scale) ∧
        ‖Body.momentum c T.2.1‖ < d/100
  shiftedRow : ∀ v, a.scaleIndex ≥ M.first →
    attach v ∈ BindingRanges.rowSpan x p a.scaleIndex true Set.univ
  belowStart : ∀ v, attach v ≠ 0 → M.first ≤ a.scaleIndex
  physical : ∀ v, ∀ᵐ z : ℝ × Space3 ∂volume, ∀ hz : a.fibreDomain M.first z.1 z.2,
    ∀ᵐ e : ReserveFibre.Occupation × (Shell a.hardCount × ReserveFibre.Occupation)
        ∂occupationMeasure.prod (hardMeasure.recoiling z.1 z.2),
      let t := e.1
      let h := e.2.1
      let q := e.2.2
      let K := fibreEmbedding z.1 z.2 hz
      a.enlarged z.1 z.2 t.1 t.2.1 c →
      (∀ j, frequency c (h j) ∈ Body.hardBand a.scale) →
      (∀ j, frequency c (q.2.1 j) ∉ Body.low a.scale ∪ Body.hardBand a.scale) →
      (symmetrization t.1 a.hardCount q.1 : ℂ) *
        x.F.wave (t.1+(a.hardCount+q.1)) (attach v)
          (Fin.append t.2.1 (Fin.append h q.2.1))
          (Fin.append t.2.2 (Fin.append (fun _ => sc) q.2.2)) =
        a.phase b.b z.1 * K.read (K.transfer (product.fibre v z.1 z.2)) e

variable {C₀ τ : ℝ}

def Row.recoil {a : Cell} (D : Row M a C₀ τ) (v : D.product.H.E) (l : ℕ) (h : Shell a.hardCount) (q : Shell l) :=
  D.product.fibre v (Body.energy c h) (Body.momentum c h + Body.momentum c q)

/-- The product coefficients use the hard total plus the added momentum
as the momentum dual to the centre, including under the inverse. -/
theorem Row.atCentre {a : Cell} (D : Row M a C₀ τ) (v : D.product.H.E) (l : ℕ)
    (h : Shell a.hardCount) (q : Shell l) (P : Space3)
    (hr : Body.momentum c h = P - Body.momentum c q) :
    D.recoil v l h q = D.product.fibre v (Body.energy c h) P := by
  simp only [Row.recoil, hr, sub_add_cancel]

theorem Row.onScale {a : Cell} (D : Row M a C₀ τ) (C : BindingRanges.Compression M)
    (v : D.product.H.E) : C.row a.scaleIndex true (D.attach v) = D.attach v := by
  by_cases hv : D.attach v = 0
  · simp [hv]
  · have hfirst := D.belowStart v hv
    have hm := D.shiftedRow v hfirst
    rw [← C.rowRange a.scaleIndex hfirst true] at hm
    obtain ⟨u, hu⟩ := hm
    rw [← hu]
    exact congrArg (fun P : Op x.H => P u) (C.rowProjection a.scaleIndex true).2

/-- The travelling bound leaves a proper low-energy restriction inside
the shifted row, even when both rows admit the same hard total. -/
theorem Row.lowUpper {a : Cell} (D : Row M a C₀ τ) (l : ℕ) (v : D.product.H.E) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave l (D.attach v) k σ ≠ 0 →
      Body.bandSum c k (Body.low a.scale) < (4/5) * Body.bandSum c k (Body.hardBand a.scale) := by
  filter_upwards [D.support l v] with k hk σ hσ
  obtain ⟨n, parts, hcut, hlo, hhi, _⟩ := hk σ hσ
  have hd := hcut.1.1
  have htravel := hcut.2.2.2.2.1
  rw [hlo, hhi]
  linarith

/-- The reserve is the strong sum of the full product ranges. In particular
one cannot enlarge it to the whole shifted row. -/
structure Product (M : Body.Assignment f p) where
  priceConstant : ℝ
  priceLoss : ℝ
  priceConstantPositive : 0 < priceConstant
  priceLossRange : priceLoss ∈ Set.Ioc (0 : ℝ) (1/2048)
  row : ∀ a : Cell, Row M a priceConstant priceLoss
  reverseInput : ∀ a : Cell, (row a).product.H.E → (row a.mate).product.H.E
  reverseAttached : ∀ a v, (row a.mate).attach (reverseInput a v) =
    x.θ.boundary.symmetry.mate ((row a).attach v)
  reverseCoefficient : ∀ a v n i, ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ k ∂volume, ∀ σ,
    (row a.mate).product.coefficient n
      ((row a.mate).product.fibre (reverseInput a v) z.1 (-z.2)) i (fun j => -k j) σ =
    conj ((row a).product.coefficient n ((row a).product.fibre v z.1 z.2) i k σ)
  apart : Pairwise (fun a z => projector (row a).attach * projector (row z).attach = 0)
  rangeSum : ∀ v, HasSum (fun a => projector (row a).attach v) (M.moving v)
  reflected : ∀ a v, let mate := x.θ.boundary.symmetry.mate
    mate (projector (row a).attach v) = projector (row a.mate).attach (mate v)
  stage : ℕ → ℕ
  stages : Tendsto stage atTop atTop
  digits : ∀ a, M.first ≤ a.scaleIndex → a.band.Nonempty →
    0 < stage a.scaleIndex ∧ (row a).product.digits =
      ⌊Real.exp ((4*Real.pi - (stage a.scaleIndex : ℝ)⁻¹)*a.scale^2)⌋₊


/-- The exact range supported on the powered cell midpoint, with all
travelling and residual coefficients retained. -/
def Product.onCell (A : Product M) (e : ℝ) (v : x.H.E) : Prop :=
  HasSum (fun a => if a.mid = e then projector (A.row a).attach v else 0) v

/-- The old clock analysis takes the same product coordinates. The blank
tail and the signed time cutoff belong to the actual clock line. -/
structure Old {Q : ℕ → Op x.H} (O : LateRanges.OldImage M Q)
    (A : Product M) {J : ℝ} (clock : BH.HighClock x f J) where
  analyse : ∀ a, Between (clock.H a.dyad) (A.row a).product.H
  fromLine : ∀ a v,
    let abs := Set.Ioo (4*r a.dyad*clock.s.h a.dyad) ((r a.dyad)^4)
    let I : Set ℝ := (fun u => (if a.positive then 1 else -1) *
      clockSpeed clock.s a.dyad * u) '' abs
    analyse a (((clock.join a.dyad).right.pull (clock.line.X.P I)) v) = analyse a v
  good : ∀ j v, HasSum (fun a : Cell => if a.dyad = j then
    (A.row a).attach (analyse a ((clock.put a.dyad).toContinuousLinearMap.adjoint
      (f.placement (f.binding (Q j v))))) else 0)
      (M.moving (f.occupied.symm (Q j v)))

def indexAt (j : ℕ) (η : ℝ) : ℕ := ⌊(η-r j/5) * (r j)^2⌋₊

def Cell.fromRead (q : Front.Fine) (η : ℝ) (side parity : Bool) : Cell :=
  ⟨q.1.1, side, parity, indexAt q.1.1 η⟩

variable {w : Field x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- Change of the remaining multiplicity coordinates at fixed hard energy
and centre momentum. The map doing this has neither coordinate as an input.
The signed quadratic phase is displayed in the actual working coefficients. -/
structure ReleaseCoordinates (A : Product M) {R : ℝ}
    (E : ReleasedColumn.Placement B R) where
  fibre : ∀ a : Cell, (A.row a).product.internal.E →L[ℂ]
    Lp x.H.E 2 (E.labelMeasure.prod (volume : Measure ℝ))
  complement : ∀ a : Cell, active R a.dyad → M.first ≤ a.scaleIndex → a.band.Nonempty →
    (A.row a).product.complement.E →ₗᵢ[ℂ] Lp x.H.E 2 (E.labelMeasure.prod (volume : Measure ℝ))
  onPair : ∀ a (hR : active R a.dyad) (hfirst : M.first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) t u, ∀ᵐ e : Front.Fine × ℝ ∂E.labelMeasure.prod volume,
    fibre a ((A.row a).product.split.pair t u) e =
      E.residual.pair (complement a hR hfirst hband u e) t
  fibreNorm : ∀ a, active R a.dyad → M.first ≤ a.scaleIndex → a.band.Nonempty →
    ∀ u, ‖fibre a u‖ = ‖u‖
  fibreSupport : ∀ a u, ∀ᵐ e : Front.Fine × ℝ ∂E.labelMeasure.prod volume,
    fibre a u e ≠ 0 → active R a.dyad ∧ M.first ≤ a.scaleIndex ∧
      e.1.1.1 = a.dyad ∧ e.2 ∈ a.band
  parityApart : ∀ a u v, ⟪fibre a u, fibre {a with parity := !a.parity} v⟫_ℂ = 0
  actual : ∀ (v : x.H.E) (side : Bool), ∀ᵐ z : ℝ × Space3 ∂volume,
    ∀ᵐ e : Front.Fine × ℝ ∂E.labelMeasure.prod volume,
      let input := if side then E.output else E.reflected
      let mate := x.θ.boundary.symmetry.mate
      let working := if side then E.working v else mate (E.working (mate v))
      input.read working (e.1, z.1, e.2, z.2) =
        ∑ parity : Bool,
          let a := Cell.fromRead e.1 e.2 side parity
          let u := (A.row a).attach.toContinuousLinearMap.adjoint working
          a.phase b.b z.1 • fibre a ((A.row a).product.fibre u z.1 z.2) e
  supported : M.moving * E.working = E.working
  radius : E.shear = b.b

/-- The old release chart and the reserve use the same travelling operator
on a product column, with the old multiplicity in its residual factor. -/
theorem ReleaseCoordinates.travelOnPair {A : Product M} {R : ℝ}
    {E : ReleasedColumn.Placement B R} (K : ReleaseCoordinates A E)
    (a : Cell) (hR : active R a.dyad) (hfirst : M.first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) (U : Op x.H) (t : x.H.E) (u : (A.row a).product.complement.E) :
    (fun e => E.residual.right.pull U (K.fibre a ((A.row a).product.split.pair t u) e))
      =ᵐ[E.labelMeasure.prod (volume : Measure ℝ)]
      (fun e => K.fibre a ((A.row a).product.split.left.pull U ((A.row a).product.split.pair t u)) e) := by
  rw [(A.row a).product.split.first]
  filter_upwards [K.onPair a hR hfirst hband t u, K.onPair a hR hfirst hband (U t) u] with e ht hu
  rw [ht, hu, E.residual.second]

/-- Equality on product columns extends to the full old release fibre. -/
theorem ReleaseCoordinates.travelIntertwines {A : Product M} {R : ℝ}
    {E : ReleasedColumn.Placement B R} (K : ReleaseCoordinates A E)
    (a : Cell) (hR : active R a.dyad) (hfirst : M.first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) (U : Op x.H) :
    ((E.residual.right.pull U).compLpL 2 (E.labelMeasure.prod volume)).comp (K.fibre a) =
      (K.fibre a).comp ((A.row a).product.split.left.pull U) := by
  apply ContinuousLinearMap.ext_on (A.row a).product.split.full
  rintro _ ⟨t, u, rfl⟩
  apply Lp.ext
  exact ((E.residual.right.pull U).coeFn_compLpL (K.fibre a ((A.row a).product.split.pair t u))).trans
    (K.travelOnPair a hR hfirst hband U t u)

/-- Comparison with the signed transform of the actual late line, before
an observation date is chosen. The same compact trim is applied on both
signs and the two signs use the existing conjugate optical transforms. -/
structure WorkingRelease (A : Product M) {Q : ℕ → Op x.H}
    (O : LateRanges.OldImage M Q) (L : Old O A B.clock) (I : QG.Canonical.BH.Inputs B) where
  /-- The countable and spectral labels allow Fubini between the joint
  Fourier measure and the direct integral used by both readings. -/
  labelSFinite : ∀ R > (0 : ℝ), SFinite (I.released.placement R).labelMeasure
  coordinate : ∀ R > (0 : ℝ), ReleaseCoordinates A (I.released.placement R)
  validLabels : ∀ᶠ j in atTop, ∀ᵐ q ∂(I.released.placement (r j)).labelMeasure,
    q.1.1 = j → ∀ X, QG.Canonical.BH.valid B.clock.s (ReleasedColumn.atAge q 0 0 X)
  stoppedRows : ∀ j (hr : 0 < r j) q X
      (hl : QG.Canonical.BH.valid B.clock.s (ReleasedColumn.atAge q 0 0 X)),
    let l := ReleasedColumn.atAge q 0 0 X
    ReleasedColumn.PromptFlight (I.released.row (r j) hr l hl q.2.2)
      (promptWave l (QG.Canonical.BH.Front.pulse I.profile l q.2.2) B.H)
  stoppedModulation : ∀ j (hr : 0 < r j) q X
      (hl : QG.Canonical.BH.valid B.clock.s (ReleasedColumn.atAge q 0 0 X)),
    (ReleasedColumn.atAge q 0 0 X).1 = j → ∀ u,
    let E := I.released.placement (r j)
    let G := stoppedRows j hr q X hl
    let ports := I.released.incident.toPorts X
    (E.travel j).modulates (G.free u) (G.stoppedBeforeModulation ports u) (G.stopped ports u)
  trim : ℕ → ℝ → ℝ
  trimSupport : ∀ j, Function.support (trim j) ⊆
    Set.Ioo (4*r j*B.clock.s.h j) ((r j)^4)
  trimPlateau : ∀ j u, u ∈ Set.Icc (8*r j*B.clock.s.h j) ((r j)^4/2) → trim j u = 1
  trimBound : ∀ j u, trim j u ∈ Set.Icc (0 : ℝ) 1
  smoothTrim : ∀ j, ContDiff ℝ ∞ (trim j)
  trimDerivative : ∃ C > (0 : ℝ), ∀ᶠ j in atTop, ∀ u,
    |deriv (trim j) u| ≤ C/(r j*B.clock.s.h j)
  travelCut : Cell → ℝ → Space3 → Op x.H
  travelWave : ∀ (a : Cell) d P n (v : x.H.E), ∀ᵐ k ∂volume,
    x.F.wave n (travelCut a d P v) k =
      if a.enlarged d P n k c then x.F.wave n v k else 0
  lineInput : ∀ j, B.clock.s.floor ≤ j → 0 < r j → Bool → (B.clock.H j).E →
    Lp x.H.E 2 ((I.released.placement (r j)).labelMeasure.prod
      (volume : Measure (ℝ × Space3)))
  lineCoefficients : ∀ j hj hr side v,
    let E := I.released.placement (r j)
    let C := I.released.completed j hj
    lineInput j hj hr side v =ᵐ[E.labelMeasure.prod volume] fun e : ReleasedColumn.ReleaseIndex =>
      let u := e.2.1
      let X := e.2.2
      let l := ReleasedColumn.atAge e.1 0 0 X
      let mate := x.θ.boundary.symmetry.mate
      if hl : l.1 = j ∧ QG.Canonical.BH.valid B.clock.s l ∧
          ScalarModel.BH.total l ∈ Set.Icc (r j/4) (4*r j) ∧ ScalarModel.BH.M l ∈ Set.Icc (r j/4) (4*r j) then
        let G := stoppedRows j hr e.1 X hl.2.1
        let raw := C.positive side v e
        let y := (E.travel j).regroup
          (E.residual.right.pull (G.stopped (I.released.incident.toPorts X) u) raw)
        trim j u • if side then y else mate y
      else 0
  /-- As in ReleaseCoordinates.actual, compare L² sections at a.e. (d,P).
  The representative of each fibre may have its own exceptional set. -/
  oldFourier : ∀ j (hstart : B.clock.s.floor ≤ j) (hj : 0 < r j) side (v : x.H.E),
    let E := I.released.placement (r j)
    let K := coordinate (r j) hj
    let u := (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding (Q j v)))
    let z := I.released.fourier (r j) side (lineInput j hstart hj side u)
    ∀ᵐ y : ℝ × Space3 ∂volume, ∀ᵐ w : Front.Fine × ℝ ∂E.labelMeasure.prod volume,
      let e : ReleasedColumn.JointIndex := (w.1, y.1, w.2, y.2)
      (if e.1.1.1 = j ∧ ReleasedColumn.workingFrequencies j e.2.1 e.2.2.1 then
        let a := Cell.fromRead e.1 e.2.2.1 side false
        E.residual.right.pull (travelCut a e.2.1 e.2.2.2) (z e)
      else 0) =
      ∑ parity : Bool,
        let a := Cell.fromRead e.1 e.2.2.1 side parity
        if ha : a.dyad = j then
          let coeff := L.analyse a (ha.symm ▸ u)
          a.phase b.b e.2.1 • K.fibre a ((A.row a).product.fibre coeff e.2.1 e.2.2.2)
            (e.1, e.2.2.1)
        else 0

/-- Missed weight just before the spatial change of coordinates. -/
def slotMissed (clock : BH.HighClock x f J) (Z : ℝ → Spectrum x.H)
    (j : ℕ) (Q : Op x.H) (y : ℝ → x.H.E) :=
  ∑' p : ℤ × ℕ,
    let b := p.1*weight clock.s j
    let z := p.2*clock.s.ζ j
    if 0 < b ∧ z ≤ 1/8 then
      ∫⁻ u in {u | 3*Δ clock.s j < clockSpeed clock.s j*u},
        ENNReal.ofReal (‖(1-Q) (BH.analysed clock Z j b z y u)‖^2)
    else 0

/-- The seven actual TT slots are measured on the recentered incoming
product. The same register supplies the vacancy and insertion on every
working dyad. -/
structure FreeSlots (A : QG.Canonical.BH.Occupation B) (I : QG.Canonical.BH.Inputs B)
    (reserve : Body.Reserve B.H) (T : Body.RegisterMap x reserve) : Prop where
  measured : ∀ q > (0 : ℝ), ∀ᶠ R in atTop, ∀ h : R ≥ A.first, ∀ i v, ‖v‖ ≤ 1 →
    ∀ t ∈ ({QG.Canonical.BH.startTime B R, Body.mark false*R^3, Body.mark true*R^3} : Set ℝ),
      ∀ j, active R j →
        let u := (A.cols i R h).atTime t v
        ∃ y, BH.LineFibre B.clock j (BH.blockVector B.clock j u) y ∧
          slotMissed B.clock B.Y.Z j (T.Q j) y ≤ ENNReal.ofReal (R^(-q))
  /-- On the scalar-sampled component the centre uses no TT momentum.
  The same radial vacancy test therefore acts on the residual factor. -/
  sampled : ∀ᶠ j in atTop, ∀ R d z v,
    let S := I.released.spatial
    ∀ᵐ p : Front.Fine × Space3 ∂(I.released.placement R).labelMeasure.prod volume,
      p.1.1.2.2.2.2.2.1 = true → p.1.2.1 = true →
      S.full j d z (T.Q j v) p = S.split.left.pull (T.Q j) (S.full j d z v p)
  incidentSeparate : ∀ᶠ j in atTop, Commute I.read.vac (T.Q j) ∧
    ∀ k ∈ Body.neighbours j, ∀ m, Commute I.read.vac (T.insert j k m)

end QG.Canonical.MovingProduct
