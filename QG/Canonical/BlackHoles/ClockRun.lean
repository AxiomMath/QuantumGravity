import QG.ScalarModel.BlackHoles.LaunchList
import QG.Canonical.BlackHoles.ClockReadings
import QG.Canonical.OneDate
import QG.Canonical.BlackHoles.IdleAdmission

/-! Volume V · The occupied clock run, including terminal reconstruction and the phase of
the recovered array. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Snapshot
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}

def taylorBody (s : Live B) (m : ℕ) (X : Space3) (R : ℝ)
    (v : x.H.E) (N : Link D L) :=
  ‖X‖ ≤ R^(1/4:ℝ) ∧ ∃ j a, ∀ n, ∀ᵐ k ∂volume,
    let z := -Complex.I*⟪X,Body.momentum c k⟫_ℝ
    x.F.wave n v k =
      (∑ i ∈ Finset.range (⌈R^4⌉₊+1), z^i/i.factorial) •
        x.F.wave n ((if threshold s.val < mass s.val m then (N.source s).partner.axis m j a else (N.source s).bodies.axis m j)) k

variable (Z : Sorted N A i h)
def occupiedWindow (s : Live B) (m : ℕ) (M R ε : ℝ) :=
  m ≤ (T.atKey s).initial ∧ |mass s.val m-M| ≤ R*min ε 1

/-- Keep a common physical neighbourhood of the filling, both marker
scales, stored angular packet and hard shell before the finite cut. -/
def bodyMask (M R : ℝ) : Set ℝ :=
  Set.Icc (R^(-7/10:ℝ)) (R^(-1/5:ℝ)) ∪ Set.Icc (R^(7/20:ℝ)) (R^(9/20:ℝ)) ∪
    Set.Icc (M/100) M

def encloses (M R : ℝ) (s : Live B) (m : ℕ) (N : Link D L) :=
  let u := mass s.val m
  |u-M| ≤ M/2 → threshold s.val < u ∧
    BodyPlacement.occupiedBands s.val u (N.source s).bodies.C ⊆ bodyMask M R

def fillingRead (t ε q C : ℝ) (Φ : Pull Letters x.H) :=
  let y := t/R^3
  let M := R*z B.pair F i y
  let W := fun (s : Live B) (m : ℕ) => {v | ∃ X, taylorBody s m X R v N}
  let A₀ := ⋃ s ∈ Z.settings, ⋃ m : ℕ, ⋃ (_ : occupiedWindow (T := T) s m M R ε), W s m
  (∀ s ∈ Z.settings, ∀ m, occupiedWindow (T := T) s m M R ε → encloses M R s m N) ∧
  ∃ (n : ℕ) (V : Iso (Dits n) x.H) (F : Channel x.H x.H) (cut : Amp → Amp),
    Real.log n ≤ C*R^2 ∧ Set.range V = (Submodule.span ℂ A₀ : Set x.H.E) ∧
    (∀ f, Amplitude f →
      cut f =ᵐ[volume] (fun k => if frequency c k ∈ bodyMask M R then f k else 0) ∧
      F.pull (unitaryOp (x.F.D f)) = Real.exp (-(normAmp (f-cut f))^2/2) •
        unitaryOp (x.F.D (cut f))) ∧
    let J := isometry (actualAt A i h t) ∘ pullOp x.J.symm ∘ F.pull
    IsChannel Φ ∧ (∀ U, Φ U = J (projector V * U * projector V +
      ev x.o U • (1-projector V))) ∧ ErrorLE Φ J (R^(-q))

variable {C C' : ℝ} {τ : Option ℝ} (X : Eye T R C C' τ)
def costNow (ε q d : ℝ) :=
  ∀ y ∈ interior B.pair F i d,
    let t := R^3*y
    ∃ Φ, fillingRead Z t ε q C' Φ ∧
      ∀ ρ, ∃ u s v, received (onSurface X A i h t) ρ u ∧
        received (Z.Y.record.pull ∘ Z.Y.d.past y) ρ s ∧ received Φ ρ v ∧
        |u-s| + |v-s| ≤ R^(lagCost τ+ε)

def nearNow (S : Scores Z) (ε ξ : ℝ) :=
  ∀ ρ : State Letters, ∀ t ∈ Set.Icc (startTime B R) (C*R^3), ∀ s,
    received (onSurface X A i h t) ρ s →
    (∀ u ∈ Set.Icc (startTime B R) (C*R^3), ∃ r,
      received (onSurface X A i h u) ρ r ∧ r ≤ s+ξ*R) →
      |S.prob (t/R^3)-fraction F| ≤ ε

def pictures (ε q d ξ : ℝ) :=
  now X A i h ε q ∧ costNow Z X ε q d ∧
    (τ = none → ∃ S : Scores Z, nearNow Z X S ε ξ)

end IdleLaw

end BH

end Snapshot

section Unpack
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}

variable (N : Link D L) (s : Live B)
def radialInverse (z : ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (e : PartnerFrame.Signs)
    (k : Space3) (η : ℝ) (v : x.H.E) :=
  let P := T.atKey s
  let w := fun ζ a => (N.image s).view z v (g,k,ζ,a)
  match z with
  | .resident axis _ _ =>
    ∑ j, ∑ l, P.packed.v j l η •
      (∫ ζ, ∫ a, conj (P.packed.pulse j ζ*P.polygonShapes.live axis e j l a) • w ζ a)
  | .departed axis t =>
    ∫ a, conj (clockLeave P.d t η*P.polygonShapes.spent axis e t a) • w η a

def unpack (z : ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (h : OldSource.ChannelIndex (T.atKey s).partnerFrame.n)
    (X : Space3) (η : ℝ) (v : x.H.E) :=
  let u := ((2*Real.pi)*Real.sqrt (2*Real.pi))⁻¹ •
    ∫ k : Space3, cis ⟪X,k⟫_ℝ •
      ∑ b : Bool, let e := (h.1.1,b)
                  conj (PartnerEntry.scalarFourier e h.1.2) • radialInverse N s z g e k η v
  ((N.source s).place z h.2).adjoint (restore x 0 (-X) u)


def inPosition (z : ScalarModel.BH.IdleLaw.Slot) (g : Mat3) (h : OldSource.ChannelIndex (T.atKey s).partnerFrame.n) (k : Space3) (u : ℝ) (v : x.H.E) :=
  let P := T.atKey s
  let w := (Real.sqrt (2*Real.pi))⁻¹ •
    ∫ η, cis (u*η) • unpack N s z g h k η v
  (P.join.mix (u-opens s.val)).adjoint w

def gridOperator (R : ℝ) (g : Mat3) (a : PartnerFrame.Signs) : Op (T.atKey s).join.total :=
  let P := T.atKey s
  let Q := x.F.energy.bounded fun e => ↑(OldSource.clipped R (e/c.mass))
  let U := P.axes.rotate g a
  let D := P.transport.energy.bounded (fun e => ↑(OldSource.clipped R e))
  let A := isometry P.transport.empty D
  P.join.joint.left.pull Q + P.join.joint.right.pull (pullOp U.symm A)

variable {N} (E : Balance N R)

/-- Use the actual successful atom and the Fourier inverse of its
own decoded slot. Separate vector-norm controls are needed for the
readout applied to the input and to its charge graph. -/
structure AppliedInverse (E : Balance N R) (s : Live B) (m : ℕ) where
  frequency : OldSource.Inverse (E.atom s m) (T.atKey s).frame.μ (T.atKey s).partnerFrame.n x.H
  position : OldSource.Inverse (E.atom s m) (T.atKey s).frame.μ (T.atKey s).partnerFrame.n (T.atKey s).join.total
  closed : ∀ U ∈ [E.η,E.waves,E.grid], Commute U (E.atom s m)

def atomError {s : Live B} {m : ℕ} (P : AppliedInverse E s m) (v : x.H.E) : ℝ≥0∞ :=
  let w := E.atom s m (E.V v)
  let μ := OldSource.readMeasure (T.atKey s).frame.μ (T.atKey s).partnerFrame.n
  let keep := E.keep s v
  let frequency := fun (p : OldSource.ReadPoint (T.atKey s).partnerFrame.n) =>
    if p.1.amount = m then unpack N s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 keep else 0
  let position := fun (p : OldSource.ReadPoint (T.atKey s).partnerFrame.n) =>
    if p.1.amount = m then inPosition N s p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 keep else 0
  let H := x.F.energy.bounded (fun e => ↑(OldSource.clipped R (e/c.mass)))
  OldSource.l2Error μ (fun p => P.frequency.read w p) frequency ^ 2 +
    OldSource.l2Error μ (fun p => P.frequency.read (E.η w) p)
      (fun p => OldSource.clipped R p.2.2.2.2 • frequency p) ^ 2 +
    OldSource.l2Error μ (fun p => P.frequency.read (E.waves w) p)
      (fun p => H (frequency p)) ^ 2 +
    if m = 0 then 0 else
      OldSource.l2Error μ (fun p => P.position.read w p) position ^ 2 +
      OldSource.l2Error μ (fun p => P.position.read (E.grid w) p)
        (fun p => gridOperator (T := T) s R p.2.1 p.2.2.1.1 (position p)) ^ 2

/-- The retained first arm is the actual cosine column of the apparatus.
The same test applies to the incident state and its true charge graph. -/
def beforeIdentification (u : x.H.E) (δ : ℝ) : Prop :=
  ∃ y, HasSum (fun j => f.occupied.symm (D.cosine j (D.Q j (lateInput f u)))) y ∧
    ‖E.before (E.V (ordinary x u)) - E.V y‖ ≤ δ ∧
    let clip := fun t => (OldSource.clipped R t : ℂ)
    OldSource.retainedCharge E.V E.before E.hard (B.prices.hard.bounded clip) (ordinary x u) y +
      OldSource.retainedCharge E.V E.before E.old ((B.prices.travelling R).bounded clip)
        (ordinary x u) y ≤ δ

def chargeIdentification (P : ∀ s m, AppliedInverse E s m) (v : x.H.E) (δ : ℝ) : Prop :=
  (∑' sm : Live B × ℕ,
    if priceWindow R sm.1 (T.atKey sm.1) sm.2 then atomError E (P sm.1 sm.2) v else 0) ≤
    ENNReal.ofReal (δ^2)

abbrev ReceiptPoint := Four × Mat3 × PartnerFrame.Signs

/-- The spent shape is read before its last date is uncomputed. Undo
the common free phase, split by J₀*, undo the remaining old phase and
return only ordinary new waves to the relative axes. -/
def rewindDate (N : Link D L) (s : Live B) (col : ℝ) (a : Option ℕ)
    (v : x.H.E) (q : ReceiptPoint) :=
  let P := T.atKey s
  let u := col-q.1.1
  let b := u-opens s.val
  let mixed := (Real.sqrt (2*Real.pi))⁻¹ •
    ∫ η, cis (u*η) • unpack N s (.departed 0 a) q.2.1 (q.2.2,none) q.1.2 η v
  let arms := (P.join.mix 0).adjoint (x.F.free (-c.length*b) mixed)
  let old := x.F.free (-c.length*opens s.val)
  let relative := unitaryOp (P.axes.rotate q.2.1 q.2.2).symm
  P.join.joint.left.pull old (P.join.joint.right.pull relative arms)

variable (Z : Sorted N A i h)

/-- Test the two exits and all residual amplitudes in the coherent
launched column, including spectators. The bound is summed before
discarding any setting or measuring the old field. -/
def terminalLaunch (δ : ℝ) : Prop :=
  ∃ basis : HilbertBasis ℕ ℂ x.H.E, ∀ v : Letters.E, ‖v‖ ≤ 1 →
    ∃ err : Live B → ℕ → ReceiptPoint → ℝ,
      (∀ s ∈ Z.settings, ∀ l, ∀ᵐ q ∂terminalMeasure (T.atKey s).frame.μ,
        let P := T.atKey s
        let source := ∑ j,
          ⟪basis l, exitOld N A i h s Z.col v j (OldSpectrum.offset Z.col q.1)⟫_ℂ •
            seed (N.source s) q.2.1 q.2.2 j
        PartnerComparison.Finished P.transport P.noSlots (err s l q) source) ∧
      (∑ s ∈ Z.settings, ∑' l,
        ∫⁻ q, ENNReal.ofReal ((err s l q)^2) ∂terminalMeasure (T.atKey s).frame.μ) ≤
          ENNReal.ofReal (δ^2)

/-- Compare the actual terminal inverse, with the last-slot projection
reinserted on the recorded new leg, before any restriction of the tape. -/
def terminalInverse (δ : ℝ) : Prop :=
  terminalLaunch Z δ ∧
  ∀ v : Letters.E, ‖v‖ ≤ 1 →
    let u := ordinary x (actualAt A i h Z.col v)
    (∑ s ∈ Z.settings,
      let P := T.atKey s
      let μ := terminalMeasure P.frame.μ
      let read := fun a q => P.join.joint.right.pull ((N.source s).E.Z a)
        (Z.view s (Z.state v) q)
      (∑' a : Option ℕ, OldSource.l2Error μ
        (rewindDate N s Z.col a (E.keep s u)) (read a) ^ 2) +
      OldSource.l2Error μ (read none) (fun _ => 0) ^ 2 +
      (∑' a : ℕ, if P.noSlots ≤ a then
        OldSource.l2Error μ (read (some a)) (fun _ => 0) ^ 2 else 0)) ≤ ENNReal.ofReal (δ^2)

/-- Adjoint of the coherent date split on the recovered new field,
including the residual. The comparison precedes restriction to a prefix. -/
def eraseDate (s : Live B) (v : x.H.E) (q : ReceiptPoint) :=
  let P := T.atKey s
  ∑' a : Option ℕ, P.join.joint.right.pull ((N.source s).E.Z a)
    (rewindDate N s Z.col a v q)

def erasedDates (δ : ℝ) : Prop :=
  ∀ v : Letters.E, ‖v‖ ≤ 1 →
    let u := ordinary x (actualAt A i h Z.col v)
    (∑ s ∈ Z.settings, OldSource.l2Error (terminalMeasure (T.atKey s).frame.μ)
      (eraseDate Z s (E.keep s u)) (Z.view s (Z.state v)) ^ 2) ≤ ENNReal.ofReal (δ^2)

def countedDates {G : Smoother} (photo : Photo G Z) : Prop :=
  ∀ s ∈ Z.settings, ∀ l,
    let P := T.atKey s
    let r := (photo.counts s).result l
    ∃ a < P.noSlots, 0 < r.m a ∧ r.m (a+1) = 0 ∧
      boundary P.d (r.m a) ∧ terminal P.d (r.m a) (r.emitted a) ∧
      (N.source s).E.Z (some a) * (photo.counts s).take l = (photo.counts s).take l

end IdleLaw

end BH

end Unpack

section Idle
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
open QG.ScalarModel.BH.IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} {D : Placement Y T} {A : Occupation B} {h : R ≥ A.first}
variable {L : Chart D} {N : Link D L}

structure Run (N : Link D L) (A : Occupation B) (h : R ≥ A.first) where
  balance : Balance N R
  inverse : ∀ s m, AppliedInverse balance s m
  read : ∀ i, Sorted N A i h
  price : ∀ i, HistoryRead (read i)
  photos : ∀ i G, Photo G (read i)
  counts : ∀ i G G' s, (photos i G).counts s = (photos i G').counts s
  dating : ∀ i, Dating (read i)
  geometry : ∀ i, GeometryRead B i R
  free : Bool → Iso Letters x.H

variable (V : Run N A h)
def idleAt (η : ℝ) (i : Bool) (C C' ε ξ γ q : ℝ) (l k : ℕ) (S : Selection)
    (I : Band) (G : Smoother) (f : ℝ → ℝ) :=
  let Z := V.read i
  let δ := R^(-q)
  arrive (T := T) A i h δ ε ∧
  (∀ t ∈ Set.Icc (startTime B R) (C*R^3),
    orbit D A i h t δ k ∧ energyTest V.balance A i h t Z.col γ ε q C' ∧
    oldArrival N A i h t δ ∧ precutLoss N A i h t δ k ∧
    ∀ v : Letters.E, ‖v‖ ≤ 1 →
      let u := actualAt A i h t v
      beforeIdentification V.balance u δ ∧
      chargeIdentification V.balance V.inverse (ordinary x u) δ ∧
      ∃ y, Graph x.D.energy.operator u y ∧
        beforeIdentification V.balance ((c.mass)⁻¹ • y) δ ∧
        chargeIdentification V.balance V.inverse ((c.mass)⁻¹ • ordinary x y) δ) ∧
  (∀ t ∈ Set.Icc Z.col (C*R^3), outgoing A i h (V.free i) t δ C' l k) ∧
  terminalResults Z ε ξ γ δ C' ∧
  terminalInverse V.balance Z δ ∧ countedDates Z (V.photos i G) ∧
  erasedDates V.balance Z δ ∧
  (∀ y ∈ interior B.pair F i γ, shellReading A b i h y δ ε f) ∧
  momentumChange A i h γ ε ∧ watts (V.photos i G) V.balance S γ ε δ l ∧
  reflected Z γ ε δ I ∧ latePrice (V.price i) (V.geometry i) γ ε η q ∧
  lastSum (V.photos i G) V.balance (V.price i) q ε γ C'

def eyes (test : Option NarrowTest) (C C' ε ξ γ q : ℝ) (l : ℕ) (I : Zone b) (e : ℝ) :=
  ∃ (X : Eye T R C C' none) (X' : Eye T R C C' (some e)),
    X.small ε l ∧ X'.small ε l ∧
    ∀ i, pictures (V.read i) X ε q γ ξ ∧ pictures (V.read i) X' ε q γ ξ ∧
      let lead := if test.isSome then max ξ ε else ξ
      ∀ y ∈ Set.Icc (pageDate B.pair F i-lead) (extinction B.pair F i-γ),
        ∃ P : PartnerTransfer X A p i h y ε (R^(-q)) I, ∀ t ∈ test,
          t.band ∈ P.bands ∧
          KineticCut.Narrow P.transfer t.band t.density t.tolerance t.moment t.block

/-- Use the tested exterior on the already selected runs. Width tends
to zero last. At each fixed width require every positive density. -/
def thin {r₀ : ℝ} (lo : A.first ≤ r₀)
    (runs : ∀ R, ∀ h : R ≥ r₀, Run N A (R := R) (lo.trans h))
    (C C' γ : ℝ) (U : Zone b) (e : ℝ) :=
  ∀ u > (0:ℝ), ∀ m : ℕ, 0 < m → ∀ n : ℕ, 0 < n → ∀ η > (0:ℝ),
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ c₀ > (0:ℝ), ∀ j : Band, j.center = u → j.width = d →
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ ξ > (0:ℝ), ∀ l : ℕ, ∀ q > (0:ℝ),
        ∀ᶠ R in atTop, ∀ h, eyes (runs R h) (some ⟨j,c₀,η,m,n⟩)
          C C' ε ξ γ (max q (1/η)) l U e

def withDating (profile : ℝ → Late.Profile F) (G : Smoother) (C C' ε ξ γ q : ℝ) (l : ℕ) :=
  ∃ X : Eye T R C C' none, X.small ε l ∧
    ∀ i, pictures (V.read i) X ε q γ ξ ∧
      let a := V.dating i
      typicalAges (V.price i) a (R^(-q)) ∧
        lastMass (V.photos i G) V.balance (V.price i) (V.geometry i) a l γ ε C ∧
        stress (V.photos i G) (V.price i) (V.geometry i) a X profile ε γ

/-- The slow choices apply to the bare readings on the selected run.
The entire stress switch must fit inside this moving interval. -/
def movingWatts (profile : ℝ → Late.Profile F) (G : Smoother) (S : Selection)
    (ε : ℝ) (l : ℕ) :=
  ∀ i, let a := V.dating i
       let control := (profile R).material
       let endTime := sourceEnd B.pair i
       let M := balanceMass (V.photos i G) (V.price i) (V.geometry i) a
       let region := {y | endTime + control.idleWidth ≤ y ∧ a.θ/4 ≤ z B.pair F i y}
       tsupport (fun y => control.idleOn R endTime a.θ (R^3*y) (M (R^3*y))) ⊆ region ∧
         ∀ y ∈ region, wattsAt (V.photos i G) (ket 0) S ε l y

def common (θ job rising join : ℝ → ℝ) :=
  ∀ i, let a := V.dating i
       a.θ = θ R ∧ a.job = job ∧ a.rising = rising ∧ a.join = join

def execute (rule : Admission.Rule x) (profile : ℝ → Late.Profile F) (N : Link D L) (A : Occupation B) :=
  ∃ η ∈ Set.Ioo (0:ℝ) 1, ∃ θ job rising join : ℝ → ℝ,
  ∃ r₀ : ℝ, ∃ lo : A.first ≤ r₀, ∃ runs : ∀ R, ∀ h : R ≥ r₀, Run N A (R := R) (lo.trans h),
    AntitoneOn θ (Set.Ici r₀) ∧ Tendsto θ atTop (𝓝 0) ∧
    (∀ R h, common (runs R h) θ job rising join ∧
      ∀ i, grantedIdle rule ((runs R h).read i)) ∧
    ∀ᶠ C in atTop,
      ∀ γ > (0:ℝ), ∀ G, ∀ I, ∀ S, ∀ f : ℝ → ℝ, Continuous f →
      (∃ d, ∀ t, |f t| ≤ d) → ∀ U : Zone b, ∀ e ∈ Set.Ioo (0:ℝ) (1/25),
      ∃ C' > C+4, thin lo runs C C' γ U e ∧
      ∀ l k, ∀ ε > (0:ℝ), ∃ ξ > (0:ℝ), ∀ q > (0:ℝ),
        ∀ᶠ R in atTop, ∀ h,
          let V := runs R h
          movingWatts V profile G S ε l ∧
          (∀ i, idleAt V η i C C' ε ξ γ q l k S I G f) ∧
          eyes V none C C' ε ξ γ q l U e ∧ withDating V profile G C C' ε ξ γ q l

def fieldOnly (rule : Admission.Rule x) (profile : ℝ → Late.Profile F) (N : Link D L) (A : Occupation B) (a : Inputs B) :=
  N.input = a ∧ calibratedLabels a ∧ pressure B a ∧ exchange B.H F ∧
    shellFraction b ∈ Set.Ioo (0.3665:ℝ) 0.3675 ∧
    Hear A ∧ bothPressures B ∧ compareParts B ∧ execute rule profile N A

end IdleLaw

end BH

end Idle

section ScalarTests
open QG.ScalarModel.BH QG.ScalarModel.Null
variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
variable {F : Barrier} {J : ℝ} {B : BH.System w f J F} {b : Radius}

def widths (B : BH.System w f J F) :=
  ∃ W : Width → ℝ, (∀ q, W q = (q.val:ℝ)*c.length) ∧
  ∀ (q : Width) (i : Bool), ∀ᶠ R in atTop, ∃ A > (4:ℝ), ∃ C > (0:ℝ),
    ∃ a : BH.Reference (B.pair.P i) (W q/(c.length*R)) J C,
      BH.conserved a w R A ∧ ‖BH.bare a w R A‖ = 1

def onceAdmitted (B : BH.System w f J F) :=
  ∀ D, CompactShapes D → ∃ a : BH.Atlas D J, BH.RegularTestsAt w F B.H a B.fitModel

open Stations in
def commonPorts (H : Harmonics) (w : Field x) (e : Background x) (S : History → Tangent) :=
  ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ Comm.delivery w e S P ∧
        ∃ U : Network w S P, Survey U

end ScalarTests

section LaunchList
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

open QG.ScalarModel

namespace FixedWidthList
open QG.ScalarModel.BH.FixedWidthList

structure ListData (a : Pair J) where
  P : ℕ → ScalarModel.BH.Shape
  profiles : dense P ∧ ∀ i, a.P i ∈ Set.range P
  order : ℕ → ℕ × QG.ScalarModel.Width
  repeated : ∀ i W, ∃ᶠ n in atTop, order n = (i,W)
  A : ℕ → ℝ
  launch : StrictMono A ∧ (∀ i, 4 < A i) ∧ Tendsto A atTop atTop
  p : ℕ → ℝ
  radius : ∀ i, p i ∈ Set.Ioc 0 (A i)
  edge : ℝ
  I : Set ℝ
  window : ∃ u v, I = Set.Ioo u v ∧ 0 < u ∧ u < v ∧ v < edge
  soft : ∀ i, ∀ W : QG.ScalarModel.Width, ∀ d ≥ (1:ℝ),
    (∫ u in Set.Ioo 0 edge, u*intensity (P i) W.val d u) < 1/8

variable {a : Pair J} (b : ListData a) (w : Field x)

def ratio (i : ℕ) :=
  (∫ u in b.I, intensity (b.P (b.order i).1) (b.order i).2.val (b.A i/b.p i) u) / b.p i

def loads :=
  (∀ i, 0 < ratio b i ∧ 2*ratio b (i+1) ≤ ratio b i) ∧
  ∀ i, ∀ ε > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ C > (0:ℝ),
    ∃ y : Reference (b.P (b.order i).1) ((b.order i).2.val/R) J C,
      conserved y w R (b.A i) ∧ ‖bare y w R (b.A i)‖ = 1 ∧
        |(y.evolution.D (y.evolution.launch (b.A i))).joinR-b.p i| ≤ ε

theorem sameWidth (W : QG.ScalarModel.Width) (i : Bool) :
    ∃ᶠ n in atTop, b.P (b.order n).1 = a.P i ∧ (b.order n).2 = W := by
  obtain ⟨j, hj⟩ := b.profiles.2 i
  exact (b.repeated j W).mono fun n h => by rw [h]; exact ⟨hj, rfl⟩

end FixedWidthList

end BH

end LaunchList

end QG.Canonical
