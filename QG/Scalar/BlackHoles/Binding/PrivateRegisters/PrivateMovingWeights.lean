import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateExpansion
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingBridge
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSector

/-! On the full ordered read the high digit has finite dimension.
All its other coefficients may see the travelling occupation, the hard
tuple and the combined added momentum. They cannot see a relative
marker momentum. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding Base
open QG.Canonical.ReserveFibre
open scoped Classical ENNReal

namespace QG.Scalar.Binding.PrivateMovingWeights

open QG.Canonical.BindingRanges (shape)
open MovingBlockSymmetrization (orderedCoefficient)
open private appendBlocks appendMeasurableEquiv appendBlocks_preserving
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization
open PrivateSector (Weight weighted Allowed)
open PrivateExpansion (Expands)
open PrivateMovingBridge (raw raw_ae orderedRead indicator_read orderedRead_ae)
open MovingFillingFamilies (ActiveCell RowCell rowCell mate)
open MovingFieldGenerators (Ordered Base)
open MovingFieldBridge (Bridge shellMeasure physical ae_shell_iff)
open PrivateSchedule (Schedule digits positive)
open PrivateMovingCell

variable {c : Constants} {b : Radius} {x : Realized c} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m) (a : ActiveCell m)

abbrev Observation (z : Cell) := Occupation × Shell z.hardCount × Space3

def observe (c : Constants) (z : Cell) (e : Ordered z) : Observation z :=
  (e.1, e.2.1, Body.momentum c e.2.2.2.1)

def base (c : Constants) (z : Cell) (y : Observation z) : Base :=
  (Body.energy c y.2.1, Body.momentum c y.2.1 + y.2.2)

def column (e : Ordered a.val) (i : Fin (digits S m)) : ℂ :=
  MovingComplement.fillingWave (PrivateMovingCell.fill S hm a) i e.2.2

private def multiplier (u : x.H.E) (i : MovingComplement.Index (digits S m)) (s : Set Base)
    (y : Observation a.val) : ℂ :=
  let z := base c a.val y
  if z ∈ s then
    if a.val.fibreDomain S.first z.1 z.2 then
      a.val.phase b.b z.1 * (OccupationRead.read x u y.1 *
        (((MovingHardGeometry.hardMeasure c a.val).halfDensity y.2.1 : ℂ) *
          PrivateCellHard.hard c a.val i.1.2.1 i.1.2.2.1 i.1.2.2.2 (shape y.2.1)))
    else 0
  else 0

private theorem factor {p q : Prop} [Decidable p] [Decidable q] (z t d f h : ℂ) :
    (if p then if q then z * (t * (d * f * h)) else 0 else 0) =
      (if p then if q then z * (t * (d * h)) else 0 else 0) * f := by
  split_ifs <;> ring

private theorem indicator_expands (u : x.H.E) (i : MovingComplement.Index (digits S m))
    (s : Set Base) :
    Expands (shellMeasure a.val) (column S hm a) (observe c a.val)
      (fun e => if (physical c a.val e).1 ∈ s then generatorRead S hm a u i (physical c a.val e)
        else 0) := by
  let j : Fin (digits S m) := ⟨i.1.1,i.2.1⟩
  refine ⟨fun y r => if r = j then multiplier S a u i s y else 0, ae_of_all _ fun e => ?_⟩
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp only [generatorRead, multiplier, observe, base, MovingFieldBridge.physical,
      HardFibreProduct.remainderMomentum, column, j, ite_true]
    exact factor _ _ _ _ _
  · intro r _ hr
    rw [ite_eq_right hr,zero_mul]
  · simp

/-- One family of digit coefficients works on all spin strings and
all occupation sectors of a curried or uncurried input. -/
theorem expands (u : Lp (product S a).internal.E 2 (volume : Measure Base)) :
    Expands (shellMeasure a.val) (column S hm a) (observe c a.val)
      (fun e => (PrivateMovingBridge.bridge S hm a).read u (physical c a.val e)) := by
  refine PrivateExpansion.expands_congr _ _ _ (orderedRead_ae S hm a u).symm ?_
  apply PrivateExpansion.expands_of_indicator_generators _ _ _ (orderedRead S hm a)
    (pairGenerators S a) (dense_pairGenerators S a) ?_ u
  intro v hv s hs hν
  exact PrivateExpansion.expands_congr _ _ _ (indicator_read S hm a ⟨v,hv⟩ hs hν)
    (indicator_expands S hm a hv.choose.1 hv.choose.2 s)

private def good (c : Constants) (z : Cell) (y : Observation z) : Prop :=
  z.enlarged (base c z y).1 (base c z y).2 y.1.1 y.1.2.1 c ∧
    ∀ i, frequency c (y.2.1 i) / (base c z y).1 ∈ Set.Ioo (1/10:ℝ) (15/100)

/-- The two tests needed in the ordered row are functions of the same
observation. Cutting the coefficient there preserves the entire read. -/
def Supported (v : MovingCellCoefficients.State a.val c S.first (digits S m)) : Prop :=
  ∀ᵐ e ∂shellMeasure a.val, (PrivateMovingBridge.bridge S hm a).read
      (MovingCellSections.curry x v) (physical c a.val e) ≠ 0 →
    a.val.enlarged (physical c a.val e).1.1 (physical c a.val e).1.2 e.1.1 e.1.2.1 c ∧
      ∀ i, frequency c (e.2.1 i) / (physical c a.val e).1.1 ∈ Set.Ioo (1/10:ℝ) (15/100)

set_option maxHeartbeats 700000 in
/-- Decompose an entire physical ordered sector into weights satisfying
the enlarged travelling test and hard-leg cuts, times its actual digit. -/
theorem weights (v : MovingCellCoefficients.State a.val c S.first (digits S m)) (hs : Supported S hm a v) (t : ℕ) :
    ∃ A : Fin (digits S m) → Weight t a.val.hardCount,
      (∀ i, Allowed c a.val (A i)) ∧ ∀ l,
        orderedCoefficient (raw S hm a v t l) =ᵐ[volume] ∑ i, weighted c (A i) (PrivateMovingCell.fill S hm a l i) := by
  obtain ⟨f,hf⟩ := expands S hm a (MovingCellSections.curry x v)
  let g (y : Observation a.val) (i : Fin (digits S m)) := if good c a.val y then f y i else 0
  let A (i : Fin (digits S m)) : Weight t a.val.hardCount :=
    fun k σ h q => g (⟨t,k,σ⟩, h, q) i
  have hg : ∀ᵐ e ∂shellMeasure a.val,
      (PrivateMovingBridge.bridge S hm a).read (MovingCellSections.curry x v) (physical c a.val e) =
        ∑ i, g (observe c a.val e) i * column S hm a e i := by
    filter_upwards [hf,hs] with e he hsup
    by_cases hw : good c a.val (observe c a.val e)
    · simpa only [g, ite_eq_left hw] using he
    · have hz := not_not.mp (fun h => hw (hsup h))
      simp only [hz, g, ite_eq_right hw, zero_mul, Finset.sum_const_zero]
  refine ⟨A,?_,?_⟩
  · intro i k σ y q hn
    exact of_not_not fun h => hn (ite_eq_right h)
  intro l
  let E := appendMeasurableEquiv t a.val.hardCount l
  have hmap := (appendBlocks_preserving t a.val.hardCount l).map_eq
  change Measure.map E _ = volume at hmap
  change ∀ᵐ k ∂volume, orderedCoefficient (raw S hm a v t l) k =
    (∑ i, weighted c (A i) (PrivateMovingCell.fill S hm a l i)) k
  rw [← hmap,E.measurableEmbedding.ae_map_iff]
  filter_upwards [ae_all_iff.mpr fun σ : Spins t => ae_all_iff.mpr fun ρ : Spins l =>
    (raw_ae S hm a v σ ρ).and (ae_shell_iff.mp hg t l σ ρ)] with q hq
  funext η
  obtain ⟨s,rfl⟩ := (appendBlocks t a.val.hardCount l).surjective η
  have heq := (hq s.1 s.2.2).1.trans (hq s.1 s.2.2).2
  change orderedCoefficient (raw S hm a v t l) (appendBlocks t a.val.hardCount l q)
    (appendBlocks t a.val.hardCount l s) = _
  simp only [E, appendMeasurableEquiv, MeasurableEquiv.coe_mk, Finset.sum_apply,
    weighted, orderedCoefficient, Equiv.symm_apply_apply]
  split
  · exact heq
  · simp only [Finset.sum_const_zero]

end QG.Scalar.Binding.PrivateMovingWeights
