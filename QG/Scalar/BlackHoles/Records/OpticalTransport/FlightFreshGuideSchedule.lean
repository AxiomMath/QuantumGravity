import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightFreshGuideProduct
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightGuideFreshChart

/-! Date-dependent original fresh guide factors for the occupied chart. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open QG.Canonical.BH.Driven QG.Canonical.RelayBank QG.Canonical.OldExchange

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {P : Tape} {D₀ : Receiver t L P}
variable {Y : Engine E} {U : Lines Y D₀}
variable {oldModes : Amp → Unitary U.guides U.guides} {oldCount : Spectrum U.guides}

/-- The finite packet list can move with the comparison date. Each date
uses fresh sectors of the same physical split and the same old guide vector. -/
def flightFreshGuideRows {α : Type} (A : Guides U oldModes oldCount) (active tail : α → t.Port → Wave)
    (hm : ∀ a w i, Measurable (freshGuidePacket A (active a) (tail a) w i))
    (hL2 : ∀ a w i, MemLp (freshGuidePacket A (active a) (tail a) w i) 2
      (modes (range A.freshLine))) :
    α → (w : FlightGuideWord t) → FlightFreshGuideWave A w :=
  fun a w => flightFreshGuideProductWave A (active a) (tail a) w (hm a w) (hL2 a w)

variable {A : Guides U oldModes oldCount} (old : A.old.E)
variable (rows : (w : FlightGuideWord t) → FlightFreshGuideWave A w)
variable {u : t.Port} {q : ℝ} {g : ℕ → U.guides.E}

/-- These are the two identities needed at a given active or retimed
guide chart. The seed condition follows from the port PVM for zero tails.
The second identity compares the native selected Weyl vector with the
occupied row of the simultaneous packet list. -/
def flightFreshGuideFactor (B : Guide U u q g)
    (hf : MemLp (detuned L u q 0) 2 volume)
    (hseed : ∀ l (off : FlightOffGuideWord u),
      let v := (rows (off.fill (0, l))).physical old
      B.V 0 (guideZeroActiveRemainder B v) = v)
    (hselected : ∀ w : FlightGuideWord t,
      freshGuideSelected A u q (w u).2 (w u).1
        (rows ((w.off u).fill (0, (w u).2))).fresh = (rows w).fresh) :
    FlightGuideFactor (fun w => (rows w).physical old) B where
  remainder l off := guideZeroActiveRemainder B ((rows (off.fill (0, l))).physical old)
  tail l off := by
    apply (B.V 0).injective
    rw [← B.whole l 0, hseed]
    rw [(rows (off.fill (0, l))).physical_population old u _ (measurableSet_singleton _)]
    simp [FlightGuideWord.degree]
  factor w := by
    let l := (w u).2
    let k := (w u).1
    let off := w.off u
    let seed := rows (off.fill (0, l))
    have hs := hseed l off
    have ht : B.remainder l (guideZeroActiveRemainder B (seed.physical old)) =
        guideZeroActiveRemainder B (seed.physical old) := by
      apply (B.V 0).injective
      rw [← B.whole l 0, hs, seed.physical_population old u _ (measurableSet_singleton _)]
      simp [seed, FlightGuideWord.degree]
    have he := freshGuideSelected_eq_column A B old seed.fresh l k _ hs ht hf
    rw [hselected w] at he
    exact he.symm

theorem flightFreshGuideFactor_seed_zero (B : Guide U u q g) (off : FlightOffGuideWord u) :
    let seed := (rows (off.fill (0, 0))).physical old
    B.V 0 (guideZeroActiveRemainder B seed) = seed := by
  dsimp only
  apply guideZeroActiveRemainder_of_zero_count B
  rw [(rows (off.fill (0, 0))).physical_population old u _ (measurableSet_singleton _)]
  simp [FlightGuideWord.degree]

variable {dates : t.Port → ℝ} {columns : t.Port → ℕ → U.guides.E}

/-- Assemble one physical chart from the native rows at a fixed date.
The theorem accepts the original retimed chart as well, provided that
its seed and selected Weyl match these same physical rows. -/
def flightJointGuideOccupationOfFresh (B : ∀ u, Guide U u (dates u) (columns u))
    (hold : ‖old‖ ≤ 1)
    (hwave : ∀ w, (sectorPair (range A.freshLine) (rows w).wave (rows w).wave).re ≤ 1)
    (factor : ∀ u, FlightGuideFactor (fun w => (rows w).physical old) (B u)) :
    FlightJointGuideOccupation B where
  vector w := (rows w).physical old
  port := factor
  norm_le_one w := by
    have hnorm : ‖(rows w).fresh‖ ≤ 1 := by
      have h := hwave w
      rw [← (rows w).fresh_norm_sq] at h
      nlinarith [norm_nonneg (rows w).fresh]
    change ‖A.split.pair old (rows w).fresh‖ ≤ 1
    rw [pairNorm]
    nlinarith [mul_nonneg (sub_nonneg.mpr hold) (norm_nonneg (rows w).fresh)]

end QG.Scalar.Records
