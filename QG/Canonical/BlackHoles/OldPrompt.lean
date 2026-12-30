import QG.Canonical.BlackHoles.BodyLaunch
import QG.Canonical.BlackHoles.Capture

/-! Volume V · Receipt on the unshifted row. Use the signed physical release at the join to
test the fixed enlarged old field list. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Canonical.OldPrompt
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape

variable {c : Constants} {x : Realized c} {w : Field x}
  {f : Factors x} {J : ℝ} {F : Barrier} {B : BH.System w f J F}

/-- The age is measured from the absolute origin in the redated label,
in crossing units. The optics itself uses the age divided by the mass. -/
def joinAge (R : ℝ) (l : Tag) : ℝ := loadTime R - shift l

/-- Recenter the travelling amplitude and apply the one-particle form of
the temporal and spatial modulation in `freePhase`. -/
def atJoin (c : Constants) (R : ℝ) (l : Tag) (a : Amp) : Amp :=
  freeFlight (c.length * joinAge R l) (DS.translate (c.length • centre l) a)

theorem atJoin_phase (c : Constants) (R : ℝ) (l : Tag) (a : Amp) (k : Space3) (j : Component) :
    atJoin c R l a k j =
      cis (-(⟪centre l,c.length • k⟫_ℝ + joinAge R l * frequency c k)) * a k j := by
  rw [real_inner_smul_right]
  simp only [atJoin, freeFlight, DS.translate, Pi.smul_apply, smul_eq_mul, frequency]
  rw [real_inner_smul_right, real_inner_comm k (centre l), ← mul_assoc]
  simp only [cis, ← Complex.exp_add, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_mul]
  congr 2
  ring

variable (I : BH.Inputs B) (R : ℝ) (hR : 0 < R)

/-- The weighted prompt in the actual transmitted arm. The parallel
phase of the conditional column acts on the vector and leaves the
displacement unchanged. -/
def travelling (q : ScalarModel.BH.Front.Fine) (hl : BH.valid B.clock.s q.1) : Amp :=
  let l := q.1
  let u := joinAge R l
  let flight := (I.released.row R hR l hl q.2.2).flight
  let pulse := (Real.sqrt (M l * total l * prompt l)) • BH.Front.pulse I.profile l q.2.2
  atJoin c R l (ReleasedColumn.armMode (c := c) B.H monopole l (flight.promptAt u pulse) 0)

theorem travelling_on {q : ScalarModel.BH.Front.Fine} (hl : BH.valid B.clock.s q.1)
    (hu : ReleasedColumn.workingAge q.1 (joinAge R q.1)) :
    travelling I R hR q hl =
      let l := q.1
      let flight := (I.released.row R hR l hl q.2.2).flight
      let pulse := (Real.sqrt (M l * total l * prompt l)) • BH.Front.pulse I.profile l q.2.2
      atJoin c R l (ReleasedColumn.armMode (c := c) B.H monopole l
        (ReleasedColumn.promptWaves (I.released.optical l hl) flight.travelBand (joinAge R l) pulse) 0) := by
  simp only [travelling, ReleasedColumn.Flight.promptOn _ _ hu]

variable {R} {d : Mesh} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {P : Tape}
  {D : Receiver t L P} {lattice : Tape} {packet : Fin lattice.n → Amp}

/-- Vacuum is required on the unlisted portion of the travelling band
only. The test retains the other factors of the conditional vector. -/
def UnlistedVacuum (list : BodyLaunch.OldList (c := c) D lattice packet) (v : x.H.E) : Prop :=
  ∀ g, Amplitude g →
    (∀ᵐ k ∂volume, outerBand R (frequency c k) ∨ g k = 0) →
    (∀ j, pairAmp (list.axis j) g = 0) →
    ev v (unitaryOp (x.F.D g)) = ev x.F.o (unitaryOp (x.F.D g))

/-- At the join one event controls both the actual prompt and the other
travelling directions. The axes and their dates come from the supplied old
list. The outer release quantifier supplies the rapid tolerance. -/
def Captured (I : BH.Inputs B) (i : Bool) (R : ℝ) (hR : 0 < R)
    {d : Mesh} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t} {P : Tape}
    {D : Receiver t L P} {lattice : Tape} {packet : Fin lattice.n → Amp}
    (list : BodyLaunch.OldList (c := c) D lattice packet) (δ : ℝ) : Prop :=
  let μ := BH.Front.distribution I.read i R
  ∃ good : Set ScalarModel.BH.Front.Fine, MeasurableSet good ∧
    1 - δ ≤ μ.real good ∧
    (∀ q ∈ good, q.1 ∈ B.core i R ∧ active R q.1.1 ∧ ScalarModel.BH.selected q.1 ∧
      BH.valid B.clock.s q.1 ∧ q.2.1 = true ∧ q.2.2 ≠ 0 ∧
      ReleasedColumn.workingAge q.1 (joinAge R q.1)) ∧
    ∀ᵐ q ∂μ, q ∈ good → ∀ hl : BH.valid B.clock.s q.1,
      let a := travelling I R hR q hl
      let b := ∑ j, pairAmp (list.axis j) a • list.axis j
      Amplitude a ∧ Amplitude (a - b) ∧ normAmp (a - b) ≤ δ ∧
        ∃ v : x.H.E, ‖v‖ = 1 ∧
          ‖(I.rows R hR q.1 hl q.2.2).Y (joinAge R q.1) - v‖ ≤ δ ∧ UnlistedVacuum list v

end QG.Canonical.OldPrompt
