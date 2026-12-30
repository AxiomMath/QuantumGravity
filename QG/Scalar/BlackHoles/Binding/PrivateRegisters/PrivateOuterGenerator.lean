import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSupport
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterRead

/-! Factorization of the marked moving read on a masked outer basis pair. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Canonical.MovingProduct QG.Canonical.ReserveFibre
open QG.ScalarModel.BH hiding Base
open QG.Canonical.BindingRanges (shape)
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateOuterGenerator

open MovingFillingFamilies (ActiveCell)
open MovingFieldGenerators (Base)
open MovingFieldBridge (physical shellMeasure ae_shell_iff)
open MovingCellInternal (Allowed split basis)
open OccupiedOuterRead (Sections)
open PrivateSchedule (Schedule digits)
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private components_ae from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
open private complementProfile frequency_separated from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingSupport
open private halfDensity_tests from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalSupport

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
  (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

/-- The complementary coefficient reads the mask and phase at the physical hard energy
and the total complementary momentum. -/
def profile (s : Set Base) (i : Allowed (digits S m)) (l : ℕ)
    (q : Shell a.val.hardCount × Shell l) (ρ : Spins l) : ℂ :=
  let z : Base := (Body.energy c q.1, Body.momentum c q.1 + Body.momentum c q.2)
  if z ∈ s ∧ a.val.fibreDomain S.first z.1 z.2 then
    a.val.phase b.b z.1 * complementProfile S hm a i (q.1, ⟨l, q.2, ρ⟩)
  else 0

/-- On a masked basis pair the ordered coefficient factors into the travelling wave
and a complementary profile independent of the travelling state. -/
theorem raw_product (t : x.H.E) (i : Allowed (digits S m))
    {s : Set Base} (hs : MeasurableSet s) (hν : (volume : Measure Base) s ≠ ∞) (n l : ℕ) :
    let I : Sections x.H (digits S m) := indicatorConstLp 2 hs hν ((split x.H _).pair t (basis _ i))
    ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
        ∀ σ : Spins n, ∀ ρ : Spins l,
          PrivateMovingBridge.components a.val (PrivateMovingBridge.orderedRead S hm a I) n l q σ ρ =
            x.F.wave n t q.1 σ * profile S hm a s i l q.2 ρ := by
  let w : PrivateMovingCell.pairGenerators S a :=
    ⟨(split x.H _).pair t (basis _ i), ⟨(t, i), rfl⟩⟩
  let I : Sections x.H (digits S m) := indicatorConstLp 2 hs hν w.val
  let B := PrivateMovingBridge.bridge S hm a
  have hgen : ∀ᵐ ze ∂B.graphMeasure,
      PrivateMovingCell.pairRead S hm a w ze = PrivateMovingCell.generatorRead S hm a t i ze := by
    apply B.ae_graph (measurableSet_eq_fun (PrivateMovingCell.measurable_pairRead S hm a w)
      (PrivateMovingCell.measurable_generatorRead S hm a t i))
    exact ae_of_all _ fun z => (PrivateMovingCell.pairRead_ae S hm a w z).trans
      (PrivateMovingCell.generatorRead_ae S hm a t i z).symm
  have hg : PrivateMovingBridge.orderedRead S hm a I =ᵐ[shellMeasure a.val] fun e =>
      if (physical c a.val e).1 ∈ s then PrivateMovingCell.generatorRead S hm a t i (physical c a.val e)
      else 0 := by
    refine (PrivateMovingBridge.indicator_read S hm a w hs hν).trans ?_
    filter_upwards [B.physicalLaw.quasiMeasurePreserving.ae hgen] with e he
    exact congrArg (fun z : ℂ => if (physical c a.val e).1 ∈ s then z else 0) he
  have hb := (ae_shell_iff (a := a.val)).mp hg n l
  apply ae_all_iff.mpr
  intro σ
  apply ae_all_iff.mpr
  intro ρ
  have ht : ∀ᵐ k : Shell n ∂volume, OccupationRead.read x t ⟨n, k, σ⟩ = x.F.wave n t k σ :=
    ae_occupation_iff.mp (OccupationRead.read_ae x t) ⟨n, σ⟩
  have ht' : ∀ᵐ q : Shell n × Shell a.val.hardCount × Shell l
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell a.val.hardCount)).prod volume)),
        OccupationRead.read x t ⟨n, q.1, σ⟩ = x.F.wave n t q.1 σ :=
    Measure.quasiMeasurePreserving_fst.ae ht
  filter_upwards [components_ae a.val (PrivateMovingBridge.orderedRead S hm a I) σ ρ, hb σ ρ, ht']
    with q hr hg ht
  refine hr.trans (hg.trans ?_)
  let z : Base := (Body.energy c q.2.1, Body.momentum c q.2.1 + Body.momentum c q.2.2)
  let d := complementProfile S hm a i (q.2.1, ⟨l, q.2.2, ρ⟩)
  change (if z ∈ s then
    if a.val.fibreDomain S.first z.1 z.2 then
      a.val.phase b.b z.1 * (OccupationRead.read x t ⟨n, q.1, σ⟩ * d)
    else 0
  else 0) = x.F.wave n t q.1 σ *
    (if z ∈ s ∧ a.val.fibreDomain S.first z.1 z.2 then a.val.phase b.b z.1 * d else 0)
  rw [ht]
  by_cases hz : z ∈ s
  · by_cases hd : a.val.fibreDomain S.first z.1 z.2
    · simp only [hz, hd, and_self, ite_true]
      exact mul_left_comm _ _ _
    · simp [hz, hd]
  · simp [hz]

/-- Nonzero profiles have off-low hard and filling legs at the prescribed filling count. -/
theorem profile_support (s : Set Base) (i : Allowed (digits S m)) (l : ℕ)
    (q : Shell a.val.hardCount × Shell l) (ρ : Spins l)
    (hn : profile S hm a s i l q ρ ≠ 0) :
    (∀ j, frequency c (q.1 j) ∉ Body.low a.val.scale) ∧
    (∀ j, frequency c (q.2 j) ∉ Body.low a.val.scale) ∧
    l = (PrivateMovingCell.layout S hm a).n + (PrivateMovingCell.layout S hm a).l + 3 := by
  unfold profile at hn
  dsimp only at hn
  split at hn
  · rename_i hz
    let d : Fin (digits S m) := ⟨i.1.1, i.2.1⟩
    have hc := right_ne_zero_of_mul hn
    change (((MovingHardGeometry.hardMeasure c a.val).halfDensity q.1 : ℂ) *
      PrivateMovingCell.fill S hm a l d q.2 ρ *
      PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape q.1)) ≠ 0 at hc
    have hD : (MovingHardGeometry.hardMeasure c a.val).halfDensity q.1 ≠ 0 :=
      fun h => left_ne_zero_of_mul (left_ne_zero_of_mul hc) (by rw [h, Complex.ofReal_zero])
    have hf := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
    obtain ⟨_, hratios, _⟩ := halfDensity_tests hD
    obtain ⟨hl, hr, _, _⟩ := PrivateMovingCell.support S hm a hf
    have hlarge := PrivateMovingCell.large S hm a
    refine ⟨fun j => (MovingCellGeometry.hardLeg_bands (S.large.trans hlarge) hz.2 (hratios j)).2,
      fun j hj => frequency_separated (S.bands a.val hlarge) (hr.2.2.2.2.2.2.2 j) (Or.inl hj), hl⟩
  · exact (hn rfl).elim

/-- The profile is zero on every other filling occupation. -/
theorem profile_vanishes (s : Set Base) (i : Allowed (digits S m)) (l : ℕ)
    (hl : l ≠ (PrivateMovingCell.layout S hm a).n + (PrivateMovingCell.layout S hm a).l + 3)
    (q : Shell a.val.hardCount × Shell l) (ρ : Spins l) :
    profile S hm a s i l q ρ = 0 := by
  by_contra hn
  exact hl (profile_support S hm a s i l q ρ hn).2.2

end QG.Scalar.Binding.PrivateOuterGenerator
