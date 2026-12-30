import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAtomRead
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockPrice
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceLevelPrice

/-! Assembly of the canonical balance from the physical reading data. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (goodClock projectBetween)
open QG.Canonical.BH.IdleLaw (Balance Chart Link Live Placement Table bodyPrice priceWindow)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L} {R : ℝ}

/-- The old range is closed and orthogonal to each admitted polygon atom. -/
structure BalanceBeforeSpace (N : Link D L) (R : ℝ) where
  space : Submodule ℂ x.H.E
  closed : IsClosed (space : Set x.H.E)
  apart : ∀ s m, priceWindow R s (T.atKey s) m → space ⟂ balanceAtomSpace N R s m

namespace BalanceBeforeSpace

variable (Q : BalanceBeforeSpace N R)

/-- The old range together with the constructed polygon level ranges. -/
def ranges : BalanceRanges x.H (Live B) :=
  balanceRangesFromPolygon N R Q.space Q.closed Q.apart

theorem rejected (s : Live B) (m : ℕ) (hm : ¬priceWindow R s (T.atKey s) m) :
    Q.ranges.atom s m = 0 :=
  balanceAtom_rejected N R s m hm

/-- Price rejection makes slot reductions necessary only on the active dyads. -/
theorem clockEventsOnActive (hslots : ∀ s : Live B, QG.ScalarModel.BH.active R s.val.1 → BalanceSlotReductions N R s)
    (s : Live B) (m : ℕ) (S : Set Four) (hS : MeasurableSet S) :
    Commute (Q.ranges.atom s m) ((balanceClockSpectrum x R).P S) := by
  by_cases hm : priceWindow R s (T.atKey s) m
  · exact balanceAtom_clock_commutes N R s m (hslots s hm.1) hm hS
  · rw [Q.rejected s m hm]
    exact Commute.zero_left _

theorem clockEvents (hslots : ∀ s, BalanceSlotReductions N R s)
    (s : Live B) (m : ℕ) (S : Set Four) (hS : MeasurableSet S) :
    Commute (Q.ranges.atom s m) ((balanceClockSpectrum x R).P S) :=
  Q.clockEventsOnActive (fun k _ => hslots k) s m S hS

end BalanceBeforeSpace

/-- Physical prices and calibrations on the canonical ranges. The level and
actual-frequency prices are supplied by the checked constructors. -/
structure BalancePhysicalPrices (Q : BalanceBeforeSpace N R) where
  hard : Op x.H
  old : Op x.H
  η : Op x.H
  waves : Op x.H
  grid : Op x.H
  hardRead : projectBetween hard Q.ranges.before (R^5)
  oldRead : projectBetween old Q.ranges.before (R^5)
  ηRead : projectBetween η Q.ranges.after (R^5)
  wavesRead : projectBetween waves Q.ranges.after (R^5)
  gridRead : projectBetween grid Q.ranges.after (R^5)
  hardOld : Commute hard old
  etaWaves : Commute η waves
  etaAtom : ∀ s m, priceWindow R s (T.atKey s) m → Commute (Q.ranges.atom s m) η
  wavesAtom : ∀ s m, priceWindow R s (T.atKey s) m → Commute (Q.ranges.atom s m) waves
  original : ∀ v, Q.ranges.before v = v →
    hard v = B.prices.hard.bounded (fun y => ↑(min (R^5) (max 0 y))) v ∧
    old v = (B.prices.travelling R).bounded (fun y => ↑(min (R^5) (max 0 y))) v
  etaAssigned : ∀ s m, priceWindow R s (T.atKey s) m →
    let ζ := Q.ranges.balanceClockPrice (balanceClockSpectrum x R) R
    ‖(η-ζ) * Q.ranges.atom s m‖ ≤ 2*r s.val.1^(-1/2:ℝ) ∧
      (m = 0 → (η-ζ) * Q.ranges.atom s m = 0)
  onEmpty : ∀ v, Q.ranges.empty v = v →
    (waves + Q.ranges.balanceClockPrice (balanceClockSpectrum x R) R) v =
      x.F.energy.bounded (fun y => ↑(min (R^5) (max 0 (y/c.mass)))) v
  vacancy : ∀ n v, (∀ᵐ k ∂volume, ∀ j, x.F.wave n v k j ≠ 0 → goodClock c R k j) →
    (∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) → Q.ranges.before v = 0

private theorem left_price_support {H : Hilbert} {U P : Op H} {cap : ℝ}
    (hP : IsSelfAdjoint P) (hU : projectBetween U P cap) : P * U = U := by
  simpa only [star_mul, hP.star_eq, hU.1.star_eq] using congrArg star hU.2.2.1

private theorem mixed_price_commutes {H : Hilbert} {ι : Type} (A : BalanceRanges H ι)
    {U V : Op H} {cap : ℝ} (hu : projectBetween U A.after cap)
    (hv : projectBetween V A.before cap) : Commute U V := by
  have huv : U * V = 0 := calc
    U * V = (U * A.after) * (A.before * V) := by
      rw [hu.2.2.1, left_price_support A.before_project.1 hv]
    _ = U * ((A.after * A.before) * V) := by simp only [mul_assoc]
    _ = 0 := by rw [A.after_before, zero_mul, mul_zero]
  have hvu : V * U = 0 := calc
    V * U = (V * A.before) * (A.after * U) := by
      rw [hv.2.2.1, left_price_support A.after_project.1 hu]
    _ = V * ((A.before * A.after) * U) := by simp only [mul_assoc]
    _ = 0 := by rw [A.before_after, zero_mul, mul_zero]
  exact huv.trans hvu.symm

private theorem admitted_atom_reduces (Q : BalanceBeforeSpace N R) (U : Op x.H)
    (h : ∀ s m, priceWindow R s (T.atKey s) m → Commute (Q.ranges.atom s m) U) :
    ∀ s m, Commute (Q.ranges.atom s m) U := by
  intro s m
  by_cases hm : priceWindow R s (T.atKey s) m
  · exact h s m hm
  · rw [Q.rejected s m hm]
    exact Commute.zero_left _

private theorem physical_price_commutes (Q : BalanceBeforeSpace N R) (P : BalancePhysicalPrices Q)
    (hR : 0 ≤ R) :
    let level := balanceLevelPrice T hR Q.ranges
    ∀ U ∈ [P.η,level,P.hard,P.old,P.waves], ∀ V ∈ [P.η,level,P.hard,P.old,P.waves],
      Commute U V := by
  let A := Q.ranges
  let level := balanceLevelPrice T hR A
  have hs : projectBetween level A.after (R^5) := balanceLevelPrice_read T hR A
  have hLevelEta := balanceLevelPrice_commutes T hR A P.η (admitted_atom_reduces Q P.η P.etaAtom)
  have hLevelWaves :=
    balanceLevelPrice_commutes T hR A P.waves (admitted_atom_reduces Q P.waves P.wavesAtom)
  have hEtaHard := mixed_price_commutes A P.ηRead P.hardRead
  have hEtaOld := mixed_price_commutes A P.ηRead P.oldRead
  have hWavesHard := mixed_price_commutes A P.wavesRead P.hardRead
  have hWavesOld := mixed_price_commutes A P.wavesRead P.oldRead
  have hLevelHard := mixed_price_commutes A hs P.hardRead
  have hLevelOld := mixed_price_commutes A hs P.oldRead
  have hEtaWaves := P.etaWaves
  have hHardOld := P.hardOld
  change ∀ U ∈ [P.η,level,P.hard,P.old,P.waves], ∀ V ∈ [P.η,level,P.hard,P.old,P.waves],
    Commute U V
  intro U hU V hV
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU hV
  rcases hU with rfl | rfl | rfl | rfl | rfl <;>
    rcases hV with rfl | rfl | rfl | rfl | rfl <;>
    first
    | assumption
    | exact Commute.refl _
    | (apply Commute.symm; assumption)

private theorem before_price_bounds (Q : BalanceBeforeSpace N R) (P : BalancePhysicalPrices Q) :
    ∀ U ∈ [P.hard,P.old], projectBetween U Q.ranges.before (R^5) := by
  simp only [List.forall_mem_cons, List.mem_singleton, forall_eq]
  exact ⟨P.hardRead, P.oldRead⟩

private theorem after_price_bounds (Q : BalanceBeforeSpace N R) (P : BalancePhysicalPrices Q)
    (hR : 0 ≤ R)
    (hslots : ∀ s : Live B, QG.ScalarModel.BH.active R s.val.1 → BalanceSlotReductions N R s) :
    let A := Q.ranges
    let level := balanceLevelPrice T hR A
    let ζ := A.balanceClockPrice (balanceClockSpectrum x R) R
    ∀ U ∈ [P.η,level,P.waves,P.grid,ζ], projectBetween U A.after (R^5) := by
  simp only [List.forall_mem_cons, List.mem_singleton, forall_eq]
  exact ⟨P.ηRead, balanceLevelPrice_read T hR Q.ranges, P.wavesRead, P.gridRead,
    Q.ranges.balanceClockPrice_read (balanceClockSpectrum x R) hR (Q.clockEventsOnActive hslots)⟩

/-- Install the complete canonical balance on the field space with the
identity isometry, the physical Fock clock, and the literal level price. -/
def balancePhysicalAssemblyOnActive (Q : BalanceBeforeSpace N R) (P : BalancePhysicalPrices Q)
    (hR : 0 ≤ R)
    (hslots : ∀ s : Live B, QG.ScalarModel.BH.active R s.val.1 → BalanceSlotReductions N R s) : Balance N R := by
  let A := Q.ranges
  let clock := balanceClockSpectrum x R
  let ζ := A.balanceClockPrice clock R
  let level := balanceLevelPrice T hR A
  have hb := before_price_bounds Q P
  have ha := after_price_bounds Q P hR hslots
  exact {
    H := x.H
    V := LinearIsometry.id
    before := A.before
    atom := A.atom
    after := A.after
    alternatives := A.alternatives
    distinct := A.distinct
    levels := A.levels
    clock := clock
    keep := balanceKeep N R
    window := balanceKeep_window N R
    rejected := Q.rejected
    follows := fun s m hm S hS => balanceAtom_follows N R s m (hslots s hm.1) hm hS
    ζ := ζ
    actual := A.balanceClockPrice_actual clock R
    η := P.η
    level := level
    hard := P.hard
    old := P.old
    waves := P.waves
    grid := P.grid
    read := ⟨ha, hb, physical_price_commutes Q P hR⟩
    failure := A.failure P.η level P.waves P.grid ζ P.hard P.old (R^5) ha hb
    assigned := fun s m hm => ⟨balanceLevelPrice_atom T hR A s m hm, P.etaAssigned s m hm⟩
    original := P.original
    empty := A.empty
    released := A.released
    onEmpty := P.onEmpty
    vacancy := P.vacancy }

/-- All-key reductions specialize to those on the active dyads. -/
def balancePhysicalAssembly (Q : BalanceBeforeSpace N R) (P : BalancePhysicalPrices Q)
    (hR : 0 ≤ R) (hslots : ∀ s, BalanceSlotReductions N R s) : Balance N R :=
  balancePhysicalAssemblyOnActive Q P hR (fun s _ => hslots s)

/-- The installed level reading is the strong sum of literal body prices on
the occupied atoms, with rejected atoms contributing zero. -/
theorem balancePhysicalAssemblyOnActive_level_sum (Q : BalanceBeforeSpace N R)
    (P : BalancePhysicalPrices Q) (hR : 0 ≤ R)
    (hslots : ∀ s : Live B, QG.ScalarModel.BH.active R s.val.1 → BalanceSlotReductions N R s)
    (v : x.H.E) :
    let E := balancePhysicalAssemblyOnActive Q P hR hslots
    HasSum (fun q : Live B × ℕ => (bodyPrice (T.atKey q.1) q.2 : ℂ) • E.atom q.1 q.2 v)
      (E.level v) :=
  balanceLevelPrice_sum T hR Q.ranges Q.rejected v

theorem balancePhysicalAssembly_level_sum (Q : BalanceBeforeSpace N R)
    (P : BalancePhysicalPrices Q) (hR : 0 ≤ R) (hslots : ∀ s, BalanceSlotReductions N R s)
    (v : x.H.E) :
    let E := balancePhysicalAssembly Q P hR hslots
    HasSum (fun q : Live B × ℕ => (bodyPrice (T.atKey q.1) q.2 : ℂ) • E.atom q.1 q.2 v)
      (E.level v) :=
  balancePhysicalAssemblyOnActive_level_sum Q P hR (fun s _ => hslots s) v

end QG.Scalar.Evaporation
