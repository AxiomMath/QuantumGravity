import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSectionMate
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAxisTest
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellMate

/-! Mate covariance of the actual packed signed coefficients on both cells. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ClockEntry (blockMate)
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (Placement)

namespace QG.Scalar.Binding.OccupiedPackedMate

open MovingCellInternal (Allowed basis)
open MovingCellSections (curry)
open MovingGraphMate (baseNeg baseNeg_preserving)
open OccupiedExtract (MeasureAxis Read embed coefficient recover readSection_ae)
open OccupiedFourier (signedTransform)
open OccupiedSection (sectionMap)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open private curryIsometry from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedPack

private theorem baseNeg_baseNeg (z : ℝ × Space3) : baseNeg (baseNeg z) = z := by
  rcases z with ⟨d, P⟩
  simp only [baseNeg, neg_neg]

private theorem cellMateMate (a : Cell) : a.mate.mate = a := by
  rcases a with ⟨j, s, p, k⟩
  cases s <;> rfl

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (j : ℕ)
    [SFinite (I.released.placement (r j)).labelMeasure]

local notation "residual" => (Placement.residual (I.released.placement (r j)))
local notation "mate" => x.θ.boundary.symmetry.mate

private theorem sectionMap_both_signs
    (hpair : ∀ u t, mate ((residual).pair u t) = (residual).pair (mate u) (mate t))
    (rows : StoppedRows I) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)
    (a : Cell) (ha : a.dyad = j) (b : ℝ) (u : (B.clock.H j).E) :
    ∀ᵐ z : ℝ × Space3 ∂volume, ∀ᵐ e ∂MeasureAxis I j,
      sectionMap I j a.mate b
        (signedTransform I j rows hj hr hm (!a.positive) (blockMate B.clock j u)) (baseNeg z) e =
      mate (sectionMap I j a b (signedTransform I j rows hj hr hm a.positive u) z e) := by
  cases hsign : a.positive
  · simp only [Bool.not_false]
    have h := OccupiedSectionMate.sectionMap_mate I j hpair rows hj hr hm a.mate ha b
      (blockMate B.clock j u)
    rw [cellMateMate a, (B.clockEntry.reversal j hj).involutive u] at h
    filter_upwards [baseNeg_preserving.quasiMeasurePreserving.ae h] with z hz
    simp only [baseNeg_baseNeg] at hz
    filter_upwards [hz] with e he
    exact (x.θ.boundary.symmetry.involutive _).symm.trans (congrArg mate he).symm
  · simpa only [Bool.not_true] using
      OccupiedSectionMate.sectionMap_mate I j hpair rows hj hr hm a ha b u

set_option maxHeartbeats 700000 in
/-- The opposite packed coefficient at the reflected clock input is the
physical mate, with the ordered axes paired on the same released measure. -/
theorem coefficient_mate {N : ℕ} (read read' : Read I j N)
    (hpair : ∀ u t, mate ((residual).pair u t) = (residual).pair (mate u) (mate t))
    (hread : ∀ i : Allowed N, ∀ᵐ e ∂MeasureAxis I j,
      read' (basis N i) e = mate (read (basis N i) e))
    (rows : StoppedRows I) (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)
    (a : Cell) (ha : a.dyad = j) (b : ℝ) (first : ℕ) (hfirst : first ≤ a.scaleIndex)
    (hband : a.band.Nonempty) (hN : 0 < N) (u : (B.clock.H j).E) :
    coefficient I j read' b a.mate first
        (signedTransform I j rows hj hr hm (!a.positive) (blockMate B.clock j u)) =
      MovingCellMate.input
        (coefficient I j read b a first (signedTransform I j rows hj hr hm a.positive u)) := by
  let g := signedTransform I j rows hj hr hm a.positive u
  let g' := signedTransform I j rows hj hr hm (!a.positive) (blockMate B.clock j u)
  let v := coefficient I j read b a first g
  let v' := coefficient I j read' b a.mate first g'
  have hv : ∀ᵐ z : ℝ × Space3 ∂volume,
      curry x v z = (embed I j read).adjoint (sectionMap I j a b g z) := by
    change ∀ᵐ z : ℝ × Space3 ∂volume,
      curry x (coefficient I j read b a first g) z = _
    rw [recover I j read b a first hfirst hband g]
    exact readSection_ae I j read b a g
  have hv' : ∀ᵐ z : ℝ × Space3 ∂volume,
      curry x v' z = (embed I j read').adjoint (sectionMap I j a.mate b g' z) := by
    change ∀ᵐ z : ℝ × Space3 ∂volume,
      curry x (coefficient I j read' b a.mate first g') z = _
    rw [recover I j read' b a.mate first hfirst hband g']
    exact readSection_ae I j read' b a.mate g'
  have hmated : ∀ᵐ z : ℝ × Space3 ∂volume,
      curry x v' (baseNeg z) = curry x (MovingCellMate.input v) (baseNeg z) := by
    filter_upwards [hv, baseNeg_preserving.quasiMeasurePreserving.ae hv',
      sectionMap_both_signs I j hpair rows hj hr hm a ha b u, MovingCellMate.curry_input x hN v]
      with z hz hz' hs hc
    change curry x v' (baseNeg z) =
      (embed I j read').adjoint (sectionMap I j a.mate b g' (baseNeg z)) at hz'
    change ∀ i : Allowed N,
      curry x (MovingCellMate.input v) (baseNeg z) i = mate (curry x v z i) at hc
    apply lp.ext
    funext i
    rw [hz', hc i, hz]
    exact OccupiedAxisTest.adjoint_mate I j read read' hpair hread _ _ hs i
  apply (curryIsometry x a.mate first N).injective
  change curry x v' = curry x (MovingCellMate.input v)
  apply Lp.ext
  filter_upwards [baseNeg_preserving.quasiMeasurePreserving.ae hmated] with z hz
  simpa only [baseNeg_baseNeg] using hz

end QG.Scalar.Binding.OccupiedPackedMate
