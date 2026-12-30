import QG.ScalarModel.BlackHoles.SortedArea
import QG.Canonical.BlackHoles.ClockChart
import QG.Canonical.BlackHoles.ClockAperture
import QG.Canonical.BlackHoles.Vacant
import QG.Canonical.BlackHoles.OldSpectrum
import QG.Canonical.BlackHoles.KineticCut
import QG.Canonical.BlackHoles.EarAccess

/-! Volume V · Momentum changes, shell readings and listening tests on the emitted field.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Recoil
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

def momentumChange (A : Occupation B) (i : Bool) (h : R ≥ A.first) (d ε : ℝ) :=
  ∀ y ∈ interior B.pair F i d, ∀ u ∈ interior B.pair F i d, y < u →
  ∀ v, ‖v‖ = 1 →
    let m := fun y => clockSquare x R (ordinary x (actualAt A i h (R^3*y) v))
    |m u-m y-(betaW B.H F).toReal/alpha F*Real.log
      (z B.pair F i y/z B.pair F i u)| ≤ ε

def shellReading (A : Occupation B) (b : Radius) (i : Bool) (h : R ≥ A.first)
    (y δ ε : ℝ) (f : ℝ → ℝ) :=
  let M := R*z B.pair F i y
  let V := actualAt A i h (R^3*y)
  clockAccess V R δ ∧ ∀ v, ‖v‖ = 1 →
    let u := ordinary x (V v)
    highScalars x R M u ≤ ENNReal.ofReal ((ε*R)^2) ∧
    ∃ z, shellCut x M u z ∧ 1-ε ≤ ‖z‖^2 ∧ ∀ j,
      let g := fun r : Space3 => f (‖r‖/M)*shellRow x z M r j
      Integrable g ∧ |(∫ r, g r)/M - ![(1/2:ℝ),1/2,0,1] j * f b.b| ≤ ε

end IdleLaw

end BH

end Recoil

section Listen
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

variable {n : ℕ}

def listening (d : ℝ → Ear n) (a : Pair J) (F : Barrier) (i : Bool) :=
  ∃ δ > (0:ℝ), ∃ L : Finset ModeIndex, ∃ I : Band, ∃ C : ℕ → ℝ,
    (∀ᶠ R in atTop, (d R).y ∈ interior a F i δ ∧ ∀ j, (d R).line j ∈ L ∧
      (d R).dist j ∈ Set.Icc (R^(7/4:ℝ)) (4*R^2) ∧ localized ((d R).form j) I ∧
      ∀ l k, ‖iteratedDeriv l ((d R).form j) k‖ ≤ C l) ∧
    ∀ j, Tendsto (fun R => ((d R).time-(d R).dist j)/R^3-(d R).y) atTop (𝓝 0)

variable (d : Ear n)

def Hear (A : Occupation B) :=
  ∀ i n (d : ℝ → Ear n), listening d B.pair F i →
  ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ h : R ≥ A.first,
    let V := actualAt A i h (d R).time
    let g := sounded (d R) c B.H R
    let N := heard (d R) F R (z B.pair F i (d R).y)
    EarAccess.test w V g R ε k ∧
    ((∀ j l, pairAmp (g j) (g l) = if j = l then 1 else 0) → thermalTest w g N V k ε) ∧
    ∀ z : Phases n, ‖z‖ ≤ 1 → ∀ v, ‖v‖ = 1 →
      let μ := (w.freeΦ (linearAxis g z)).law (ordinary x (V v))
      Integrable (fun a => a^k) μ ∧
      ‖Complex.I^k*(∫ a, a^k ∂μ) - iteratedDeriv k (fun t : ℝ => gramCircular g N (t • z)) 0‖ ≤ ε

end IdleLaw

end BH

end Listen

section Eyes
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

def positiveSpan (x : Realized c) (H : Harmonics) (K : ℝ) (Q : Wave → Wave)
    (D : BankMode x) :=
  ∀ i, ∃ (j : ModeIndex) (f : Wave), (j.degree:ℝ) ≤ K ∧ MemLp f 2 volume ∧
    (∀ᵐ h ∂volume, h ≤ 0 → f h = 0) ∧
    D.f i =ᵐ[volume] dilate c.length (mode H j (Q f))

structure Eye (T : Table B) (R C C' : ℝ) (τ : Option ℝ) where
  χ : ℝ → ℝ
  Q : Wave → Wave
  band : positiveBand (fun k => ↑(χ k)) ∧ (∀ k, χ k ∈ Set.Icc 0 1)
  old : ∀ j, active R j →
    {h | r j * h ∈ plateau (r j) 16} ⊆ _root_.interior {k | χ k = 1}
  wide : ∀ s : Live B, active R s.val.1 →
    let P := T.atKey s
    tsupport P.join.χ ⊆ _root_.interior {k | χ k = 1} ∧
    (∀ j ∈ P.gates.slots.I P.initial, ∀ h ∈ tsupport (port P.d j.2 0), χ h = 1) ∧
    ∀ m, main P.d m → ∀ j ∈ P.gates.slots.I m,
      tsupport (port P.d j.2 0) ⊆ _root_.interior {k | χ k = 1}
  mask : speedCut χ (Set.Icc (2*edge R τ) ((C+4)*R^3)) Q
  modes : BankMode x
  spanning : positiveSpan x B.H (angularLimit R τ) Q modes
  covers : fills x B.H (angularLimit R τ) Q modes
  trueRead : Channel x.H x.H
  limit : modes.extract ⌈R^5⌉₊ trueRead.pull
  lab : Channel x.H x.H
  memory : KineticCut.Capped modes ⌈R^5⌉₊ trueRead lab
  access : Accessible (shell x (edge R τ) (C'*R^3)) lab.pull
  short : Wave → Wave
  localQ : speedCut χ (Set.Icc (-2*edge R τ) (6*edge R τ)) short
  rest : BankMode x
  missed : ∀ j : ModeIndex, (j.degree:ℝ) ≤ angularLimit R τ →
    ∀ f, MemLp f 2 volume → (∀ᵐ h ∂volume, h ≤ 0 → f h = 0) →
    let v := dilate c.length (mode B.H j (short f-Q (short f)))
    rest.P v =ᵐ[volume] v

variable {C C' : ℝ} {τ : Option ℝ} (E : Eye T R C C' τ)

def Eye.small (ε : ℝ) (j : ℕ) :=
  rankCost E.rest.n ⌈R^5⌉₊ ≤ R^(lagCost τ+ε) ∧
  tsupport E.χ ⊆ Set.Icc (R^(-1-ε)) (R^(-1+ε)) ∧
  ∀ n ≤ j, ∀ k, ‖iteratedDeriv n E.χ k‖ ≤ R^((n:ℝ)+ε)

def onSurface (E : Eye T R C C' τ) (A : Occupation B) (i : Bool) (h : R ≥ A.first) (t : ℝ) :=
  isometry (actualAt A i h t) ∘ E.lab.pull

def now (A : Occupation B) (i : Bool) (h : R ≥ A.first) (ε q : ℝ) :=
  (∃ σ s, VectorInput E.lab.pull x.o σ ∧ EntropyRead σ s ∧ s ≤ R^(-q)) ∧
  ∀ t ∈ Set.Icc (startTime B R) (C*R^3),
    ErrorLE (onSurface E A i h t)
      (isometry (actualAt A i h t) ∘ E.trueRead.pull) (R^(-q)) ∧
    ∀ ρ, ∃ s, received (onSurface E A i h t) ρ s ∧
      |s/R^2-curve B.pair F i (t/R^3)| ≤ ε

end IdleLaw

end BH

end Eyes

section Partners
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

variable {I H K W : Hilbert}

variable {C C' : ℝ} (E : Eye T R C C' none)

/-- One full interior spectral list and the same exterior receiver for
the Bell experiment and all subsequent restrictions on that list. -/
structure PartnerTransfer (E : Eye T R C C' none) (A : Occupation B)
    (p : Body.Calibration b) (i : Bool) (h : R ≥ A.first) (y ε δ : ℝ) (Z : Zone b) where
  collar : ℝ
  bands : Finset Band
  stock : 0 < collar ∧ collar ≤ ε ∧ bandStock bands collar
  interior : InteriorRead (x := x) p Z (R*z B.pair F i y) R collar bands
  spectral : KineticCut.SpectralList B.H interior
  transfer : KineticCut.Transfer interior E.modes E.lab E.trueRead (actualAt A i h (R^3*y)) δ
  decoder : code transfer.split (isometry (actualAt A i h (R^3*y)) ∘ transfer.physical.pull)
    (Z.share*volumeEntropy (R*z B.pair F i y)) (ε*R^2) δ
  sizes : ∀ ρ, ∃ σ,
    Reduced (isometry (actualAt A i h (R^3*y)) ∘ transfer.physical.pull) ρ σ ∧
      partnerSizes transfer.split σ (volumeEntropy (R*z B.pair F i y)) Z.share (ε*R^2) δ ∧
      (Z.high = dagger b.b → converse transfer.split σ
        ((1-Z.share)*volumeEntropy (R*z B.pair F i y) + ε*R^2) ε)

def partnersAt (A : Occupation B) (p : Body.Calibration b) (i : Bool)
    (h : R ≥ A.first) (y ε δ : ℝ) (Z : Zone b) :=
  Nonempty (PartnerTransfer E A p i h y ε δ Z)

/-- A fixed kinetic test before any subspace or input. -/
structure NarrowTest where
  band : Band
  density : ℝ
  tolerance : ℝ
  moment : ℕ
  block : ℕ

end IdleLaw

end BH

end Partners

section Terminal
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

variable {s : Live B}
def opened (_N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) :=
  let j := s.val.1
  let y := D.sine j (late D A i h j t v)
  (D.sigma j).P ({s.val} ×ˢ Set.univ) (L.positive j y)

def exitOld (N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) (j : Fin (T.atKey s).orient) :
    RecoilSpace x.H :=
  (N.source s).old j (opened N A i h s t v)

def idealExit (N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first)
    (s : Live B) (t : ℝ) (v : Letters.E) (q : Four) (g : Mat3) (a : PartnerFrame.Signs) :=
  let P := T.atKey s
  ∑ j, P.join.joint.pair (exitOld N A i h s t v j (OldSpectrum.offset t q))
     (P.transport.out (seed (N.source s) g a j))

def terminalMeasure (μ : Measure Mat3) : Measure (Four × Mat3 × PartnerFrame.Signs) :=
  volume.prod (μ.prod Measure.count)

structure Sorted (N : Link D L) (A : Occupation B) (i : Bool) (h : R ≥ A.first) where
  col : ℝ
  ready : 0 < col
  K : Hilbert
  state : Iso Letters K
  settings : Finset (Live B)
  aperture : ClockAperture.Aperture R settings
  active : ∀ s ∈ settings, activeKey B s.val ∧ BH.active R s.val.1 ∧
    date (T.atKey s) (origin B.Y i R) (T.atKey s).noSlots + 2*R^(5/2:ℝ) ≤ col
  seen : Live B → Op K
  setting : (∀ s, Body.project (seen s)) ∧ Pairwise (fun s t => seen s * seen t = 0)
  view : ∀ s, K.E →L[ℂ] Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ)
  norm : ∀ s v, ‖seen s v‖ = ‖view s v‖
  leg : Live B → Bool → Channel K x.H
  onLeg : ∀ s l U, Commute (seen s) ((leg s l).pull U) ∧
    ∀ v, ∀ᵐ p ∂terminalMeasure (T.atKey s).frame.μ,
      let P := (T.atKey s).join.joint
      view s ((leg s l).pull U v) p =
        (if l then P.right.pull U else P.left.pull U) (view s v p)
  clock : Spectral K Four
  restore : ∀ U, MeasurableSet U → ∀ s v,
    ∀ᵐ p ∂terminalMeasure (T.atKey s).frame.μ,
      view s (clock.P U v) p = if p.1 ∈ U then view s v p else 0
  raw : Hilbert
  split : Split x.H K raw
  collect : Channel x.H raw
  width : ℝ
  access : Accessible (shell x (R^2) (width*R^3)) (collect.pull ∘ split.right.pull) ∧
    ∀ U ∈ commutant (shell x (R^2) (width*R^3)), collect.pull (split.left.pull U) = U
  tape : Tape
  Y : Readout tape
  order : Channel K tape.H
  lastOld : Fin tape.n
  release : Live B → ℕ → Fin tape.n
  placement : ∀ s ∈ settings, ∀ k < (T.atKey s).noSlots,
    lastOld < release s k ∧
    tape.time (release s k) = date (T.atKey s) (origin B.Y i R) (k+1)/R^3
  disjoint : ∀ s ∈ settings, ∀ t ∈ settings, ∀ k < (T.atKey s).noSlots,
    ∀ l < (T.atKey t).noSlots, release s k = release t l → s=t ∧ k=l
  pass : ∀ U, Y.record.pull U =
    isometry (actualAt A i h col) (collect.pull (split.right.pull (order.pull U)))
  blank : VacuumRestriction x (collect.pull ∘ split.right.pull ∘ order.pull) Y.blank

variable (Z : Sorted N A i h)
def Sorted.branch (s : Live B) (v : Letters.E) := Z.seen s (Z.state v)
def Sorted.weight (s : Live B) (v : Letters.E) := ‖Z.branch s v‖^2
def Sorted.bareOld (s : Live B) (j : Fin (T.atKey s).orient) : RecoilSpace x.H :=
  OldSpectrum.inOffset x.H Z.col (exitOld N A i h s Z.col (ket 0) j)

def Sorted.bareWeight (s : Live B) : ℝ := OldSpectrum.weight (H := OldSpectrum.carrier x.H) (Z.bareOld s)

theorem Sorted.bareWeight_eq (s : Live B) :
    Z.bareWeight s = ∑ j, ‖exitOld N A i h s Z.col (ket 0) j‖^2 := by
  change (∑ j, ‖OldSpectrum.inOffset x.H Z.col (exitOld N A i h s Z.col (ket 0) j)‖^2) = _
  simp only [LinearIsometry.norm_map]

theorem Sorted.bareWeight_le (s : Live B) :
    Z.bareWeight s ≤ ‖opened N A i h s Z.col (ket 0)‖^2 := by
  rw [Z.bareWeight_eq]
  exact (N.source s).switch _

def Sorted.mean (s : Live B) (v : Letters.E) (k : Bool) (M : Op x.H) :=
  (ev (Z.branch s v) ((Z.leg s k).pull M)).re

def angularReach (δ : ℝ) :=
  ∀ v : Letters.E, ‖v‖ ≤ 1 →
    let u := ordinary x (actualAt A i h Z.col v)
    ‖u - Z.aperture.cut u‖ ≤ δ

def oneCollection (ε δ C : ℝ) :=
  angularReach Z δ ∧
  Z.width ≤ C ∧ |Z.col/R^3-extinction B.pair F i| ≤ ε ∧
  Real.log (Fintype.card Z.tape.String) ≤ R^C ∧
  Z.tape.time Z.lastOld ∈ Set.Ico (sourceEnd B.pair i-ε) (sourceEnd B.pair i) ∧
  Z.Y.last ≤ Z.col/R^3 ∧
  (∃ σ : State x.H, (∀ U, σ.read U = ev x.o U) ∧
    ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.left.pull)
      (constantMap Letters σ) δ) ∧
  ErrorLE (isometry (actualAt A i h Z.col) ∘ Z.collect.pull ∘ Z.split.right.pull)
    (isometry Z.state) δ ∧
  (∃ v, EntropyRead Z.Y.blank v ∧ v ≤ δ) ∧
  ∀ v, ‖v‖ = 1 → 1-δ ≤ ∑ s ∈ Z.settings, Z.weight s v ∧
    ∃ e : ∀ s, Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ),
      (∀ s ∈ Z.settings, ∀ᵐ p ∂terminalMeasure (T.atKey s).frame.μ,
        e s p = idealExit N A i h s Z.col v p.1 p.2.1 p.2.2) ∧
      (∑ s ∈ Z.settings, ‖Z.view s (Z.state v) - e s‖^2) ≤ δ^2

end IdleLaw

end BH

end Terminal

section Chronology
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
variable (Z : Sorted N A i h)

def clockEffect (Z : Sorted N A i h) (U : Op Z.K) :=
  (∃ S, MeasurableSet S ∧ U = Z.clock.P S) ∨ (∃ s, U = Z.seen s) ∨
    ∃ φ : Four × Mat3 × PartnerFrame.Signs → Four × Mat3 × PartnerFrame.Signs,
      ∀ s ∈ Z.settings,
      let μ := terminalMeasure (T.atKey s).frame.μ
      Measure.QuasiMeasurePreserving φ μ μ ∧ ∀ v, ∀ᵐ p ∂μ,
        Z.view s (U v) p = Z.view s v (φ p)

def binAlgebra (Z : Sorted N A i h) (s : Live B) (k : ℕ) :=
  let P := T.atKey s
  let M := generated {U | ∃ (j : Bin) (a : ℂ), j.2 > 0 ∧
    U = unitaryOp (x.F.D (a • wave c B.H P.d j (-(k:ℤ))))}
  {U | ∃ V ∈ M, U = Z.seen s * (Z.leg s true).pull V + ev x.o V • (1-Z.seen s)}

def oldWave (Z : Sorted N A i h) (j : Fin Z.tape.n) (t : ℝ) (G : BandPackets)
    (k : ℕ) (m : ModeIndex) :=
  let u := Z.tape.time j
  u = t-k*G.sep/R^2 ∧ ∀ s ∈ Z.settings,
    let P := T.atKey s
    ∃ V : Amp, V = dilate (length c R) (mode B.H m (bandWave G k)) ∧
      ∀ a : ℂ, ∃ M ∈ Z.tape.algebra {j}, ‖M‖ ≤ 1 ∧
        ∀ v, ‖v‖ ≤ 1 →
          let U := unitaryOp (x.F.D (a • PaddedSort.toFrozen c R t V))
          ‖ev (Z.branch s v) ((Z.leg s false).pull U-Z.order.pull M)‖ ≤ (period P.d)⁻¹

def historical (Z : Sorted N A i h) (s : Live B) :=
  generated {U | ∃ A, U = Z.seen s * (Z.leg s false).pull A}

/-- One coherent superposition in the prescribed padded basis. Its
reconstruction is compared in joint norm before any partial trace.
All failure outputs of the physical order are included in the errors. -/
structure JointSort (δ : ℝ) where
  layout : PaddedSort.Layout T R Z.tape Z.settings Z.lastOld Z.release
  vacant : layout.Vacant Z.Y.blank δ
  sorted : Iso Letters Z.tape.H
  oldPackets : ∀ j : OldGrid.Early Z.tape Z.lastOld,
    oldWave Z j.1 (Z.tape.time Z.lastOld)
      (layout.grid.band j) (layout.grid.place j) (layout.grid.harmonic j)
  padding : ∀ v a, (¬ ∃ s ∈ Z.settings, layout.accepts s a) → ⟪ket a, sorted v⟫_ℂ = 0
  coherent : ∀ v, ‖v‖ ≤ 1 →
    ∃ e : ∀ s, Lp (T.atKey s).join.total.E 2 (terminalMeasure (T.atKey s).frame.μ),
      (∀ s ∈ Z.settings, ∀ᵐ p ∂terminalMeasure (T.atKey s).frame.μ,
        e s p = ∑ a : Z.tape.String, ⟪ket a, sorted v⟫_ℂ • layout.vector s a p) ∧
      (∑ s ∈ Z.settings, ‖Z.view s (Z.state v) - e s‖^2) ≤ δ^2
  joint : ErrorLE (isometry Z.state ∘ Z.order.pull) (isometry sorted) δ
  delivered : ErrorLE Z.Y.record.pull (isometry sorted) δ
  cuts : ∀ y, ErrorLE (Z.Y.record.pull ∘ Z.Y.d.past y)
    (isometry sorted ∘ Z.Y.d.past y) δ

def chronology (ε δ : ℝ) :=
  (∃ a : JointSort Z δ, a.layout.grid.refines ε) ∧
  let old := Z.tape.algebra (Z.tape.through (Z.tape.time Z.lastOld))
  (∀ U, clockEffect Z U → ‖U‖ ≤ 1 →
    ∃ V ∈ Z.tape.algebra {Z.lastOld}, ‖V‖ ≤ 1 ∧ ∀ v, ‖v‖ ≤ 1 → ‖ev (Z.state v) (U-Z.order.pull V)‖ ≤ δ) ∧
  ∀ s ∈ Z.settings,
    (∀ U ∈ historical Z s, ‖U‖ ≤ 1 →
      ∃ V ∈ old, ‖V‖ ≤ 1 ∧ ∀ v, ‖v‖ ≤ 1 → ‖ev (Z.state v) (U-Z.order.pull V)‖ ≤ δ) ∧
    ∀ k < (T.atKey s).noSlots,
      individual Z.state Z.order.pull
        (Z.tape.algebra {Z.release s k}) (binAlgebra Z s k) δ

variable {s : ScalarModel.BH.IdleLaw.Setting} (P : Opening B s)
def score : ℕ → ℕ → ℝ → ℝ
  | 0,m,b => if Real.log (dimension P.d m) < b then 1 else 0
  | n+1,m,b =>
    ∑' α : ScalarModel.BH.IdleLaw.Word, let p := transition P.gates m α
                 p * score n (m-index α) (b-Real.log p)

structure Scores (Z : Sorted N A i h) where
  old : ∀ s : Live B, 0 < Z.bareWeight s → State (OldSpectrum.carrier x.H)
  columns : ∀ s hs, Diagonalizes
    (OldSpectrum.normalized (H := OldSpectrum.carrier x.H) (Z.bareOld s) hs) (old s hs)

variable {Z} (S : Scores Z)
def Scores.prob (y : ℝ) :=
  ∑ s ∈ Z.settings, if h : 0 < Z.bareWeight s then
    let P := T.atKey s
    Z.bareWeight s * ∑' j,
      let u := wt (S.old s h) j
      u * score P (stepAt P R (origin B.Y i R) y) P.initial (-Real.log u)
  else 0

theorem Scores.conditional (s : Live B) (h : 0 < Z.bareWeight s) (U : Op (OldSpectrum.carrier x.H)) :
    (Z.bareWeight s : ℂ) * (S.old s h).read U = ∑ j, ⟪Z.bareOld s j,U (Z.bareOld s j)⟫_ℂ := by
  rw [← (S.columns s h).1 U]
  exact OldSpectrum.normalized_read (H := OldSpectrum.carrier x.H) (Z.bareOld s) h U

def aggregate (ξ ε : ℝ) :=
  ∀ ρ : State Letters, ∀ τ, Reduced Z.Y.record.pull ρ τ →
    ∀ y, peak Z.Y.d τ Z.Y.last y (ξ*R) →
      |S.prob y-fraction F| ≤ ε ∧ peakRead (Z.Y.bit y) (S.prob y) ε

def terminalResults (Z : Sorted N A i h) (ε ξ γ δ C : ℝ) :=
  oneCollection Z ε δ C ∧ chronology Z ε δ ∧
    pageTests B.pair F i Z.Y R ε ξ 2 γ δ ∧
    (∃ S : Scores Z, aggregate S ξ ε) ∧
    ∀ y ∈ Set.Icc 0 Z.Y.last, γ ≤ Page.h B.pair F i y-capacity B.pair F i y →
      calibratesBit (Z.Y.bit y) Set.univ (R^(-2+ε))

theorem sameTerminal (Z : Sorted N A i h) (ε ξ γ δ C : ℝ)
    (p : terminalResults Z ε ξ γ δ C) (ρ : State Letters) (u v : ℝ)
    (hu : u ∈ Set.Icc 0 Z.Y.last) (hv : v ∈ Set.Icc 0 Z.Y.last) :
    ∃ τ, Reduced Z.Y.record.pull ρ τ ∧
      (∃ s, Z.Y.d.size τ (Z.tape.through u) s) ∧ ∃ t, Z.Y.d.size τ (Z.tape.through v) t :=
  commonState B.pair F i Z.Y R ε p.2.2.1.1 ρ u v hu hv

end IdleLaw

end BH

end Chronology

section Calorimeter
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

variable {s : Live B} (P : Opening B s.val)

def phForm (B : BH.System w f J F) (G : Smoother) (R t : ℝ) (D : Finset ModeIndex) (I : ModeIndex → Set ℝ)
    (f g : Amp) :=
  ∑ i ∈ D, ∫ v, kernel G R (t-v)*conj (phAxis c B.H i (I i) f v)*phAxis c B.H i (I i) g v

def counter (T : Table B) (s : Live B) (l : Bin) (a : ℕ) (e : ℝ) (v : x.H.E) :=
  let f := wave c B.H (T.atKey s).d l (-(a:ℤ))
  ∀ t g, Amplitude g →
    ⟪v,x.F.expVec (g+((cis t-1)*pairAmp f g) • f)⟫_ℂ = cis (t*e) * ⟪v,x.F.expVec g⟫_ℂ

structure Record (P : Opening B s.val) where
  emitted : ℕ → ScalarModel.BH.IdleLaw.Word
  m : ℕ → ℕ
  initial : m 0 = P.initial
  down : ∀ a, m (a+1)+index (emitted a) = m a
  finish : m P.noSlots = 0
  allowed : ∀ a, m a > 0 → 0 < transition P.gates (m a) (emitted a)

structure Counts (T : Table B) (P : Opening B s.val) where
  n : ℕ
  result : Fin n → Record (s := s) P
  take : Fin n → Op x.H
  measure : (∀ l, Body.project (take l)) ∧ Pairwise (fun l k => take l * take k = 0)
  packet : ∀ l,
    let u := result l
    PartnerHistory.Separated P.ports P.noSlots u.emitted ∧
      ∃ a < P.noSlots, PartnerWalk.crossing s.val (u.m a) (u.m (a+1)) ∧
        P.history.CountProjection P.noSlots u.emitted a (take l)
  grid : ∀ l a, a < P.noSlots → ∀ j : Bin, 0 < j.2 → j.2 ∉ P.ports.lines →
    ∀ v, counter (T := T) s j a ((result l).emitted a j) (take l v)

variable (G : Smoother)
def openingDate (_Z : Sorted N A i h) (s : Live B) (a : ℕ) :=
  date (T.atKey s) (origin B.Y i R) a

def contribution (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (q : Selection) (a : ℕ) (t : ℝ) :=
  (r.emitted a).sum fun l n =>
    let ω := mass s.val l.2
    if measures q l.1 (R*ω) then n*ω*kernel G R (t-openingDate Z s a) else 0

def watthour (Z : Sorted N A i h) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (q : Selection) (t : ℝ) :=
  ∑ a ∈ Finset.range (T.atKey s).noSlots, contribution G Z s r q a t

structure Photo (G : Smoother) (Z : Sorted N A i h) where
  counts : ∀ s, Counts (T := T) (s := s) (T.atKey s)
  phase : Live B → Selection → ℝ → Op x.H
  aperture : Live B → Selection → ModeIndex → Set ℝ
  bands : ∀ s ∈ Z.settings, ∀ q i j,
    (i,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial →
    measures q i (R*mass s.val j) →
    tsupport (port (T.atKey s).d j 0) ⊆ _root_.interior (aperture s q i)
  mask : ∀ s ∈ Z.settings, ∀ q i,
    IsCompact (aperture s q i) ∧ aperture s q i ⊆ Set.Ioi 0 ∧
    (∀ h ∈ aperture s q i, ∃ j,
      (i,j) ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
      measures q i (R*mass s.val j) ∧ h ∈ PartnerPorts.portBand (T.atKey s).d j) ∧
    ∀ j, j ∈ (T.atKey s).ports.lines ∨
      (i,j) ∉ (T.atKey s).gates.slots.I (T.atKey s).initial ∨
      ¬measures q i (R*mass s.val j) →
      Disjoint (tsupport (port (T.atKey s).d j 0)) (aperture s q i)
  physical : ∀ s ∈ Z.settings, ∀ q t,
    quadratic x ⌈R^5⌉₊
      (phForm (B := B) G R (t-openingDate Z s 0) (T.atKey s).d.list (aperture s q))
      (phase s q t)

end IdleLaw

end BH

end Calorimeter

section Watt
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
variable {G : Smoother} {Z : Sorted N A i h} (P : Photo G Z) (E : Balance N R)

def freqWeight (v : Letters.E) (s : Live B) (l : Fin (P.counts s).n) :=
  Z.mean s v true ((P.counts s).take l)

def signal (v : Letters.E) (f : ∀ s, Record (s := s) (T.atKey s) → ℝ) :=
  ∑ s ∈ Z.settings, ∑ l, freqWeight P v s l * f s ((P.counts s).result l)

def line (v : Letters.E) (s : Live B) (j : Bin) (t : ℝ) :=
  ∑ l, freqWeight P v s l * ∑ a ∈ Finset.range (T.atKey s).noSlots,
    (((P.counts s).result l).emitted a j:ℝ) * mass s.val j.2 * kernel G R (t-openingDate Z s a)

def power (v : Letters.E) (q : Selection) (t : ℝ) :=
  signal P v fun s r => watthour G Z s r q t

def fourierPower (v : Letters.E) (q : Selection) (t : ℝ) :=
  ∑ s ∈ Z.settings, Z.mean s v true (P.phase s q t)

def entryPrice (s : Live B) (T : Table B) :=
  mass s.val (T.atKey s).initial+(T.atKey s).d.partner

def remaining (Z : Sorted N A i h) (G : Smoother) (s : Live B)
    (r : Record (s := s) (T.atKey s)) (t : ℝ) :=
  entryPrice s T - ∫ u in Set.Iic t,
    let partner := ∑ a ∈ Finset.range (T.atKey s).noSlots,
      if threshold s.val < mass s.val (r.m a) ∧ mass s.val (r.m (a+1)) ≤ threshold s.val then
        (T.atKey s).d.partner * kernel G R (u-openingDate Z s a) else 0
    watthour G Z s r none u + partner

def coupled (v : Letters.E) (t ε : ℝ) :=
  let u := actualAt A i h t v
  let w := E.V (ordinary x u)
  ∃ (D : Spectrum E.H) (μ : Measure Plane),
    D.operator = everywhere E.level ∧ IsProbabilityMeasure μ ∧
    μ.map Prod.fst = D.law w ∧
    (∀ S, MeasurableSet S →
      let z := if 0 ∈ S then (1:ℝ) else 0
      (μ.map Prod.snd).real S = z + signal P v (fun s r =>
        (if remaining Z G s r t ∈ S then 1 else 0)-z)) ∧
    (∫⁻ p, ENNReal.ofReal ((p.1-p.2)^2) ∂μ) ≤ ENNReal.ofReal (ε^2)

/-- Undated count and phase readings at scaled time y, before any
change of the kernel at the last levels. -/
def wattsAt (v : Letters.E) (q : Selection) (ε : ℝ) (l : ℕ) (y : ℝ) :=
      let u := R^3*y
      let a := limiting F q (z B.pair F i y)
      signal P v (fun s r => (R^2*watthour G Z s r q u-a)^2) ≤ ε^2 ∧
      (∑ s ∈ Z.settings, Z.mean s v true ((R^2 • P.phase s q u-a • (1 : Op x.H))^2)) ≤ ε^2 ∧
      |power P v q u-fourierPower P v q u| ≤ R^(-4+ε) ∧
      (0 < l →
        |iteratedDeriv l (power P v q) u| ≤ R^(-5+ε)*W R/((W R)^l) ∧
        (∑ s ∈ Z.settings, ∑' j, |iteratedDeriv l (line P v s j) u|) ≤ R^(-5+ε)*W R/((W R)^l))

def watts (q : Selection) (d ε δ : ℝ) (l : ℕ) :=
  (∀ s ∈ Z.settings, main (T.atKey s).d (T.atKey s).initial ∧
    ∀ Q i, P.aperture s Q i ⊆ Set.Icc (R^(-1-ε)) (R^(-1+ε))) ∧
  ∀ v, ‖v‖ = 1 → 1-δ ≤ signal P v (fun _ _ => 1) ∧
    ∀ y ∈ interior B.pair F i d,
      let u := R^3*y
      wattsAt P v q ε l y ∧
      (q = none →
        let w := E.V (ordinary x (actualAt A i h u v))
        |(ev w E.level).re-signal P v (fun s r => remaining Z G s r u)| ≤ R^(-3/4+ε) ∧
        coupled P E v u (R^(-3/4+ε)))

end IdleLaw

end BH

end Watt

section Backwards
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

variable {s : ScalarModel.BH.IdleLaw.Setting} (P : Opening B s)

def Configuration.accepted (r : Configuration) (l : Finset Bin) (C : ℕ) :=
  r.total ≤ C ∧ ScalarModel.BH.IdleLaw.part r.escaping l ∧ ScalarModel.BH.IdleLaw.part r.returning l ∧
    r.mark < IdleLaw.residual P.d l r.residual

def post (l : Finset Bin) (r : Configuration)
    (v : P.walk.slot.rem.E) :=
  let m := r.residual+index r.returning
  let k := P.gates.slots.label l m r.returning r.mark
  if h : k < dimension P.d m ∧ ∀ j ∈ r.escaping.support, 0 < j.2 then
    P.walk.body m ⟨k,h.1⟩ (P.walk.S (P.walk.slot.V ⟨r.escaping,h.2⟩ v))
  else 0

structure Inversion (P : Opening B s) where
  bins : Finset Bin
  upper : bins = P.gates.slots.I P.initial
  ceiling : ℕ
  room : 3*P.initial < ceiling ∧ (ceiling:ℝ) ≤ r s.1^4
  S : Op P.walk.K
  mix : ∀ t, Configuration.accepted P t bins ceiling → ∀ v,
    HasSum (fun r : Configuration => if Configuration.accepted P r bins ceiling then
      passiveEntry (F := F) (s := s) bins r t • post P bins r v else 0) (S (post P bins t v))
  lower : Bool → Bin → Op P.walk.K
  action : ∀ t, Configuration.accepted P t bins ceiling → ∀ j ∈ bins, ∀ a v,
    lower a j (post P bins t v) =
      Real.sqrt ((if a then t.escaping else t.returning) j) • post P bins (t.lower a j) v
  failure : ∀ v, (∀ r, Configuration.accepted P r bins ceiling → ∀ u, ⟪post P bins r u,v⟫_ℂ = 0) →
    S v = 0 ∧ ∀ a j, lower a j v = 0

variable {P} (G : Inversion P)
def axisOp (j : Bin) (a : Arm) :=
  match a with
  | .A => G.S*G.lower false j*G.S.adjoint
  | .B => G.S*G.lower true j*G.S.adjoint
  | .C => G.lower false j
  | .D => G.lower true j

def rewound (a : ℕ) :=
  (unitaryOp P.walk.U^(a+1)).comp
    P.walk.out.symm.toLinearIsometry.toContinuousLinearMap

def back (j : ScalarModel.BH.IdleLaw.Site) (b : Act) : Op x.H :=
  match b with
  | none => 1
  | some (a,up) =>
      let U := rewound (P := P) j.1
      let O := axisOp G j.2 a
      U.adjoint.comp ((if up then O.adjoint else O).comp U)

end IdleLaw

end BH

end Backwards

section Echo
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

variable {s : Live B} {Z : Sorted N A i h}
def window (Z : Sorted N A i h) (s : Live B) (y : ℝ)
    (I : Band) (p : ScalarModel.BH.IdleLaw.Site) :=
  p.2 ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
    |openingDate Z s p.1-R^3*y| ≤ R^(3/2:ℝ) ∧ R*mass s.val p.2.2 ∈ I.range

def interference (Z : Sorted N A i h) (s : Live B)
    (Y : Inversion (T.atKey s)) (p r : ScalarModel.BH.IdleLaw.Site) (a b : Act) (u v : Letters.E) :=
  ⟪Z.branch s u, (Z.leg s true).pull ((T.atKey s).axes.pull ((back Y p a).adjoint * back Y r b)) (Z.branch s v)⟫_ℂ

def reflected (Z : Sorted N A i h) (d ε δ : ℝ) (I : Band) :=
  ∃ Y : ∀ s : Live B, Inversion (T.atKey s),
    ∀ v, ‖v‖ ≤ 1 → ∀ u, ‖u‖ ≤ 1 → ∀ y ∈ interior B.pair F i d, ∀ a b,
    ∀ p r : Live B → ScalarModel.BH.IdleLaw.Site, ∀ S ⊆ Z.settings,
    (∀ s ∈ S, window Z s y I (p s) ∧ window Z s y I (r s)) →
    (∑ s ∈ S,
      let k := R*mass s.val (p s).2.2
      let Q := correlation F (p s).2.1 (z B.pair F i y*k)
      let target := if (p s = r s ∨ a = none ∨ b = none) then Q a b else 0
      ‖interference Z s (Y s) (p s) (r s) a b u v -
        target * ⟪Z.branch s u,Z.branch s v⟫_ℂ‖) ≤
          (if (a = none) ≠ (b = none) ∨ (∀ s ∈ S, p s ≠ r s) then δ else ε) ∧
    ∃ D : Live B → Op x.H, (∀ s ∈ S,
      annihilates x (wave c B.H (T.atKey s).d (p s).2 (-((p s).1:ℤ))) ⌈R^5⌉₊ (D s)) ∧
      (∑ s ∈ S,
        let diff := back (Y s) (p s) (some (.D,false))-D s
        Z.mean s v true ((T.atKey s).axes.pull (diff.adjoint*diff))) ≤ δ^2

def relativeStress (F : Barrier) (b : ℝ → ℝ) (m : ℝ) (i : ModeIndex)
    (χ : ℝ → ℝ) (cold : Bool) (P : Plane → Stress) :=
  let g := Late.vacMetric m b
  ∃ (Y : ℝ → Plane → ℂ) (S : ℝ → Plane → Stress),
    (∀ k > (0:ℝ), Late.comparison F i (m*k) m b cold (Y k) ∧
      Late.variation g i (Y k) (S k) {p | 2*m < p.2}) ∧
    (∀ p, 2*m < p.2 → P p = ∫ k in Set.Ioi (0:ℝ),
      ((if cold then 1 else -1)*χ k^2*thermal (m*k)/(2*Real.pi*k)) • S k p) ∧
    (¬cold → ∀ v, ContinuousWithinAt P {p | 2*m ≤ p.2} (v,2*m)) ∧
    ∀ u r, 2*m < r → -4*Real.pi*r^2*(P (u,r)).1 1 0 =
      ∫ k in Set.Ioi (0:ℝ), χ k^2*k*occupation F i (m*k)/(2*Real.pi)

def bothPressures (B : BH.System w f J F) :=
  ∀ m > (0:ℝ), ∀ n i, ∀ χ, positiveBand (fun t => ↑(χ t : ℝ)) →
    ∀ cold : Bool, ∃ P, relativeStress F (B.designs.static (r n)).b m i χ cold P ∧
      (integrated fun j k => k*occupation F j (m*k)).toReal = alpha F/m^2

end IdleLaw

end BH

end Echo

section OldFlux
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
variable {G : Smoother} {Z : Sorted N A i h} (P : Photo G Z) (E : Balance N R)

def retime (B : BH.System w f J F) (s : Live B) (O : Aperture.Optics B.travel (tag s.val))
    (a d : ℝ) :=
  let m := M (tag s.val)
  a + m*O.coordinate (opens s.val/m) ((opens s.val-d)/m)

def oldForm (B : BH.System w f J F) (s : Live B) (O : Aperture.Optics B.travel (tag s.val))
    (I : Finset ModeIndex) (R a : ℝ) (S : Set ℝ) (f g : Amp) :=
  let v := fun i h d => phAxis c B.H i (Set.Icc (R^(-3:ℤ)) (R^2)) h (opens s.val-d)
  ∑ i ∈ I, ∫ d in {d | retime B s O a d ∈ S}, conj (v i f d) * v i g d

structure HistoryRead (Z : Sorted N A i h) where
  optics : ∀ s : Live B, Aperture.Optics B.travel (tag s.val)
  path : ∀ s, Aperture.lossless (optics s)
  frozenCoordinate : ∀ s ∈ Z.settings,
    let U := opens s.val / M (tag s.val)
    (∀ v, 0 < deriv ((optics s).coordinate U) v) ∧
    ∀ l (hl : valid B.clock.s l), key l = s.val → selected l →
      (optics s).coordinate U =
        (N.input.released.optical l hl).coordinate (opens s.val / M l)
  lines : Finset ModeIndex
  all : ∀ j : ModeIndex, (j.degree:ℝ) ≤ R^(1/16:ℝ) → j ∈ lines
  density : Live B → Letters.E → ℝ → ℝ → ℝ
  positive : ∀ s v u t, 0 ≤ density s v u t
  regular : ∀ s ∈ Z.settings, ∀ v, Integrable (Function.uncurry (density s v)) ∧
    (∀ t, Integrable (fun a => density s v a t)) ∧ Continuous (fun t => ∫ a, density s v a t)
  restore : ∀ s ∈ Z.settings, ∀ S, MeasurableSet S →
    ∃ Q : ℝ → Op x.H, (∀ a, quadratic x ⌈R^5⌉₊ (oldForm B s (optics s) lines R a S) (Q a)) ∧
      ∀ v, ∀ᵐ a ∂volume, ∫ t in S, density s v a t =
        ∫ X, ∫ g, ∫ h, (ev (Z.view s (Z.state v) ((a,X),g,h))
          ((T.atKey s).join.joint.left.pull (Q a))).re
          ∂Measure.count ∂(T.atKey s).frame.μ ∂volume
  clock : Live B → ℕ → Letters.E → ℝ
  assigned : ∀ s ∈ Z.settings, ∀ a v,
    let u := ordinary x (actualAt A i h Z.col v)
    let X := N.image s
    clock s a v =
      ∑ j : Fin 3, ∫ g, ∫ k, ∫ ζ, ∫ y,
        ζ*‖X.view (.departed j (some a)) (X.focus u) (g,k,ζ,y)‖^2
        ∂volume ∂volume ∂volume ∂(T.atKey s).frame.μ

variable (O : HistoryRead Z)
def oldFlux (v : Letters.E) (t : ℝ) := ∑ s ∈ Z.settings, ∫ a, O.density s v a t
def lastEnergy (v : Letters.E) := ∑ s ∈ Z.settings, ∑ a ∈ Finset.range (T.atKey s).noSlots,
  O.clock s a v
def newActual (Z : Sorted N A i h) (v : Letters.E) :=
  ∑ s ∈ Z.settings, Z.mean s v true
    (x.F.energy.bounded fun a => ↑(min (R^5) (max 0 (a/c.mass))))
def inputEnergy (A : Occupation B) (i : Bool) (h : R ≥ A.first) (v : Letters.E) :=
  measuredEnergy x ((A.cols i R h).enter v)

def gridStep (s : Live B) (P : Opening B s.val) (r : Record (s := s) P) (a : ℕ) :=
  let e := mass s.val (index (r.emitted a))
  let crosses := threshold s.val < mass s.val (r.m a) ∧ mass s.val (r.m (a+1)) ≤ threshold s.val
  e + if crosses then P.d.partner else 0

def gridEnergy (s : Live B) (P : Opening B s.val) (r : Record (s := s) P) :=
  ∑ a ∈ Finset.range P.noSlots, gridStep s P r a

def lastSum (q ε d C : ℝ) :=
  ∀ v, ‖v‖ = 1 →
    let mg := signal P v (fun s r => gridEnergy s (T.atKey s) r)
    let m := inputEnergy A i h v
    let u := lastEnergy O v
    let e := ∫ t, oldFlux O v t
    let entry := ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T
    (∀ s ∈ Z.settings, threshold s.val < mass s.val (T.atKey s).initial) ∧
    Integrable (oldFlux O v) ∧
    |mg-entry| + |e+mg+u-m| + |newActual Z v-entry| +
      |e+newActual Z v+u-m| ≤ R^(-q) ∧
    |u*Real.sqrt (Real.log R)/R-1| ≤ ε ∧
    ∀ y ∈ interior B.pair F i d,
      let x₀ := E.V (ordinary x (actualAt A i h (R^3*y) v))
      |(ev x₀ E.ζ).re-u| ≤ C*R^(-1/2:ℝ) ∧ |(ev x₀ E.η).re-u| ≤ C/(R*Real.log R^2)

def clipped (B : BH.System w f J F) (t : ℝ) (l : Tag) :=
  if h : valid B.clock.s l then
    let A := B.wave.value l h
    M l-(∫ u in (0:ℝ)..max 0 (min (last l) (age l t)),
      accepted (B.designs.design (total l)) (ρ A.h u))/M l
  else 0

def instantaneous (B : BH.System w f J F) (t : ℝ) (l : Tag) :=
  if h : valid B.clock.s l then
    if age l t ∈ Set.Icc 0 (last l) then
      accepted (B.designs.design (total l)) (ρ (B.wave.value l h).h (age l t))/(M l)^2
    else 0
  else 0

def lateTail (s : Live B) :=
  let l := tag s.val
  ∫ a, ∫ t in Set.Ici (a + M l*(last l + r s.val.1)), O.density s (ket 0) a t

def latePrice (U : GeometryRead B i R) (d ε η q : ℝ) :=
  let m := inputEnergy A i h (ket 0)
  let left := fun t => m - ∫ v in Set.Iic (max t (W R)), oldFlux O (ket 0) v
  (∀ t ∈ Set.Icc (startTime B R) (Late.t₀ R),
    |left t-U.ret t| ≤ R^(-3/2+ε)) ∧
  (∀ t ≥ Late.t₀ R, |left t-expect (labels B i R) (clipped B t)| ≤ R^(-1/2+ε)) ∧
  (∀ t ≥ (1-η)*Late.t₀ R, oldFlux O (ket 0) t ≤ R^(-2+ε)) ∧
  (∑ s ∈ Z.settings, lateTail O s) ≤ R^(-q) ∧
  ∀ y ∈ Set.Icc d (sourceEnd B.pair i-d),
    Integrable (fun l => if selected l then instantaneous B (R^3*y) l else 0) (labels B i R) ∧
    |oldFlux O (ket 0) (R^3*y) - expect (labels B i R) (instantaneous B (R^3*y))| ≤ R^(-4+ε) ∧
    |R^2*oldFlux O (ket 0) (R^3*y)-alpha F/(z B.pair F i y)^2| ≤ ε

end IdleLaw

end BH

end OldFlux

section Dating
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
variable {G : Smoother} {Z : Sorted N A i h} (P : Photo G Z) (E : Balance N R)
variable (O : HistoryRead Z) (U : GeometryRead B i R)

structure Dating (Z : Sorted N A i h) where
  θ : ℝ
  cut : 0 < θ ∧ ∀ s ∈ Z.settings, (T.atKey s).d.x₀ < θ
  job : ℝ → ℝ
  positive : smoothDensity job 130 145
  rising : ℝ → ℝ
  ramps : step rising 0 1
  join : ℝ → ℝ
  bridge : step join (1/3) (2/3)
  ages : Live B → Set ℝ
  typical : ∀ s, MeasurableSet (ages s) ∧ ∀ a ∈ ages s,
    |a-origin B.Y i R| ≤ R^(1/4:ℝ)

variable (J₀ : Dating Z)
def typicalAges (δ : ℝ) :=
  (∀ s ∈ Z.settings, openingDate Z s (T.atKey s).noSlots + 2*terminalWidth R ≤ Z.col) ∧
  (∑ s ∈ Z.settings, ‖Z.clock.P (Prod.fst ⁻¹' (J₀.ages s)ᶜ)
    (Z.branch s (ket 0))‖^2) ≤ δ ∧
  (∑ s ∈ Z.settings, ∫ a in (J₀.ages s)ᶜ, ∫ t, O.density s (ket 0) a t) ≤ δ

def ordinaryStep (s : Live B) (r : Record (s := s) (T.atKey s)) (a : ℕ) :=
  let d := (T.atKey s).d
  J₀.θ*R ≤ mass s.val (r.m a) ∧ ¬(boundary d (r.m a) ∧ terminal d (r.m a) (r.emitted a))

def ordinaryPart (G : Smoother) (j : Bin) (s : Live B) (r : Record (s := s) (T.atKey s)) (t : ℝ) :=
  ∑ a ∈ Finset.range (T.atKey s).noSlots, if ordinaryStep J₀ s r a then
    (r.emitted a j:ℝ)*mass s.val j.2*kernel G R (t-openingDate Z s a) else 0

def contemporary (s : Live B) (j : Bin) (t : ℝ) :=
  ∑ l, freqWeight P (ket 0) s l *
    ordinaryPart J₀ G j s ((P.counts s).result l) t

def newPower (t : ℝ) :=
  signal P (ket 0) (fun s r =>
    ∑ a ∈ Finset.range (T.atKey s).noSlots,
      let w := t-openingDate Z s a
      let m := mass s.val (r.m a)
      let A := if ordinaryStep J₀ s r a then kernel G R w else finalKernel G R w
      let e := if threshold s.val < m ∧ mass s.val (r.m (a+1)) ≤ threshold s.val then
        (T.atKey s).d.partner else 0
      mass s.val (index (r.emitted a))*A + e*finalKernel G R w) +
    ∑ s ∈ Z.settings, ∑ a ∈ Finset.range (T.atKey s).noSlots,
      O.clock s a (ket 0)*finalKernel G R (t-openingDate Z s a)

def oldPower (G : Smoother) (t : ℝ) :=
  ∫ u, kernel G R (t-u)*J₀.rising ((u-Late.t₀ R)/R^2+2)*
    ∑ s ∈ Z.settings, ∫ a in J₀.ages s,
      let m := M (tag s.val)
      let V := last (tag s.val)
      O.density s (ket 0) a u*(1-J₀.rising (((u-a)/m - V)/r s.val.1-1))

def joining (G : Smoother) (t : ℝ) :=
  let β := J₀.join ((t-Late.t₀ R)/R^2)
  (β-1)*deriv U.ret (Late.t₀ R) + β*oldPower O J₀ G t

def difference :=
  U.ret (Late.t₀ R) - ∫ t in Set.Ici (Late.t₀ R), joining O U J₀ G t+newPower P O J₀ t

def supplied (t : ℝ) :=
  joining O U J₀ G t + difference P O U J₀ * J₀.job (t/R^3)/R^3 + newPower P O J₀ t

def balanceMass (t : ℝ) :=
  if t < Late.t₀ R then U.ret t else ∫ u in Set.Ici t, supplied P O U J₀ u

def lastMass (l : ℕ) (d ε C : ℝ) :=
  let M := balanceMass P O U J₀
  let p := supplied P O U J₀
  let v := fun t => E.V (ordinary x (actualAt A i h t (ket 0)))
  let t₀ := Late.t₀ R
  |difference P O U J₀| ≤ R^(-1+ε) ∧
    J₀.θ ≤ ε ∧ (∀ s ∈ Z.settings, (T.atKey s).d.x₀ + 1/Real.sqrt (Real.log R) ≤ ε*J₀.θ) ∧
    IntegrableOn p (Set.Ici t₀) ∧ M t₀ = U.ret t₀ ∧ ContDiffAt ℝ 1 M t₀ ∧
    HasDerivAt M (deriv U.ret t₀) t₀ ∧
    (∀ t ≥ t₀, 0 ≤ newPower P O J₀ t ∧ newPower P O J₀ t ≤ p t ∧ HasDerivAt M (-p t) t ∧
      (Z.col ≤ t → M t = 0) ∧ (∀ n : ℕ, ContDiffAt ℝ n p t) ∧
      |iteratedDeriv l p t| ≤ R^(-2+ε)/(W R)^l ∧
      |M t-inputEnergy A i h (ket 0) +
        ∫ u in Set.Iic t, oldFlux O (ket 0) u+newPower P O J₀ u| ≤ R^(-3/4+ε)) ∧
    (∀ t ∈ Set.Icc (startTime B R) (C*R^3),
      |M t/R-z B.pair F i (t/R^3)| ≤ ε ∧ squares E.left (v t) (M t) ≤ R*ε ∧
      (t ≤ (sourceEnd B.pair i-d)*R^3 → |M t-means B i R t| ≤ R^(-1/2+ε))) ∧
    ∀ y, Late.interior B.pair F i true d y →
      let t := R^3*y
      |R^2*p t-alpha F/(z B.pair F i y)^2| ≤ ε ∧ |deriv p t| ≤ R^(-5+ε) ∧
      (sourceEnd B.pair i < y →
        |(ev (v t) (E.level+E.ζ)).re-M t| ≤ R^(-1/2+ε) ∧
        |(ev (v t) (E.level+E.η)).re-M t| ≤ R^(-3/4+ε))

end IdleLaw

end BH

end Dating

section SortedArea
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
variable {G : Smoother} {Z : Sorted N A i h} (P : Photo G Z) (E : Balance N R)
variable (O : HistoryRead Z) (U : GeometryRead B i R)

variable (J₀ : Dating Z)
def linesOf (D : Late.Data F) :=
  ∃ f : Fin D.lines.length ↪ Live B × Bin,
    (∀ l, let s := (f l).1
          let j := (f l).2
          s ∈ Z.settings ∧ j ∈ (T.atKey s).gates.slots.I (T.atKey s).initial ∧
            (D.lines.get l).i = j.1 ∧ (D.lines.get l).j = j.2 ∧
            (D.lines.get l).scale = s.val.2.1 ∧ (D.lines.get l).mass = Z.weight s (ket 0) ∧
            (D.lines.get l).gap = spacing s.val ∧
            (D.lines.get l).flux = contemporary P J₀ s j) ∧
    ∀ s ∈ Z.settings, ∀ j ∈ (T.atKey s).gates.slots.I (T.atKey s).initial, (s,j) ∈ Set.range f

variable {C C' : ℝ} (X : Eye T R C C' none)
def areaSum (Z : Sorted N A i h) (r : ℝ → ℝ) (ε : ℝ) :=
  ∀ t ∈ Set.Icc (Late.t₀ R) (C*R^3),
    let y := t/R^3
    let a := Late.area r t/4
    let c := capacity B.pair F i y
    let e := c+curve B.pair F i y
    ∃ u v, received (Z.Y.record.pull ∘ Z.Y.d.past y) (stateAt 0) u ∧
      received (onSurface X A i h t) (stateAt 0) v ∧
      |a/R^2-c| ≤ ε ∧ |(a+u)/R^2-e| ≤ ε ∧ |(a+v)/R^2-e| ≤ ε

def compareParts (B : BH.System w f J F) :=
  ∀ i, let a := B.pair
       let e := pageDate a F i
       let s := fun y => capacity a F i y + curve a F i y
       StrictMonoOn s (Set.Icc 0 e) ∧ StrictAntiOn s (Set.Icc e (extinction a F i)) ∧
       ∀ y ∈ Set.Icc e (extinction a F i), s y = 2*capacity a F i y

def stress (profile : ℝ → Late.Profile F) (ε γ : ℝ) :=
  ∃ (j : Late.Shell b) (D : Late.Data F) (H : Late.Mean j D U) (r : ℝ → ℝ)
      (c₀ : ℝ),
    D.toProfile = profile R ∧ Late.innerCalibration j D U ε ∧ j.floor = Real.log R ∧ j.β = J₀.join ∧
    D.M = balanceMass P O U J₀ ∧ D.power = supplied P O U J₀ ∧
    linesOf P J₀ D ∧ D.material.idleWidth < ε ∧
    |200*(Mstar B.Y i R/R)^3-sourceEnd B.pair i| ≤ D.material.idleWidth/2 ∧
    (∀ s ∈ Z.settings,
      openingDate Z s 0/R^3 < sourceEnd B.pair i + D.material.idleWidth) ∧
    (∀ t, D.on t = D.material.idleOn R (sourceEnd B.pair i) J₀.θ t (D.M t)) ∧
    Late.calibratedLimit B.designs.reference c₀ ∧
    (∀ t ≥ Late.t₀ R, ∀ a ≥ (0:ℝ), |H.N (t,a)-1| ≤ R^(-2+ε)) ∧
    Late.shrink H r true D.power ε γ ∧
    (∀ y, Late.interior B.pair F i true γ y → Late.correctionRate j D U r (R^3*y) c₀ ε) ∧
    AntitoneOn (Late.area r) (Set.Ici (Late.t₀ R)) ∧ areaSum X Z r ε

end IdleLaw

end BH

end SortedArea

end QG.Canonical
