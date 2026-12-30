import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChart
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMateAxes
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOutput
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellMate
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate

/-! The physical mate of the actual occupied chart on the joint release measure. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Cell)
open QG.Canonical.ReleasedColumn (JointIndex)
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Binding.OccupiedChartMate

open GlobalTableSpectrum (floor)
open MovingCellInternal (internal basis split)
open MovingCellSections (curry)
open MovingDigitSupply (digits digits_pos)
open MovingGraphMate (baseNeg baseNeg_preserving internalMate internalMate_apply)
open OccupiedChart (extend row row_ae)
open OccupiedMateAxes (Positive ordered ordered_read_mate)
open OccupiedOutput (joint reverseMomentum)
open private internalMate_pair from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingGraphMate

set_option maxHeartbeats 1800000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)
    (G : Positive x.H μ n) (S : Split x.H x.H x.H)
    (hpair : ∀ u t, x.θ.boundary.symmetry.mate (S.pair u t) =
      S.pair (x.θ.boundary.symmetry.mate u) (x.θ.boundary.symmetry.mate t))
    (a : Cell) (ha : floor n ≤ a.scaleIndex ∧ a.band.Nonempty)

local notation "base" => (volume : Measure (ℝ × Space3))
local notation "fibre" => (μ.prod (volume : Measure ℝ))
local notation "mate" => x.θ.boundary.symmetry.mate

include hpair

private theorem extend_mate (u : (internal x.H (digits a.scaleIndex)).E) :
    ∀ᵐ e ∂fibre,
      extend μ S (ordered x μ G) a.mate ha (internalMate x (digits a.scaleIndex) u) e =
        mate (extend μ S (ordered x μ G) a ha u e) := by
  let N := digits a.scaleIndex
  let J := split x.H N
  let A : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a,rfl,ha.2⟩
  let M := RowMate.mateOp x.θ.boundary.symmetry
  let E := extend μ S (ordered x μ G) a ha
  let E' := extend μ S (ordered x μ G) a.mate ha
  let L := E'.toContinuousLinearMap.comp (internalMate x N)
  let R := (M.compLpL 2 fibre).comp E.toContinuousLinearMap
  have hLR : L = R := by
    apply ContinuousLinearMap.ext_on (MovingFieldGenerators.dense_pairGenerators
      (first := floor n) (N := fun _ => N) x A (digits_pos a.scaleIndex))
    rintro _ ⟨⟨t,i⟩,rfl⟩
    change E' (internalMate x N (J.pair t (basis N i))) =
      M.compLpL 2 fibre (E (J.pair t (basis N i)))
    rw [internalMate_pair]
    apply Lp.ext
    let D := (ordered x μ G {a with parity := false} rfl ha.1 ha.2).read a.parity
    let D' := (ordered x μ G {a.mate with parity := false} rfl ha.1 ha.2).read a.parity
    have hpos : ∀ᵐ e ∂fibre, E (J.pair t (basis N i)) e = S.pair (D (basis N i) e) t :=
      MovingReleaseFibre.extension_onPair J S D t (basis N i)
    have hneg : ∀ᵐ e ∂fibre,
        E' (J.pair (mate t) (basis N i)) e = S.pair (D' (basis N i) e) (mate t) :=
      MovingReleaseFibre.extension_onPair J S D' (mate t) (basis N i)
    have hread : ∀ᵐ e ∂fibre, D' (basis N i) e = mate (D (basis N i) e) :=
      ordered_read_mate x μ G a ha.1 ha.2 a.parity i
    filter_upwards [hpos, hneg, hread, M.coeFn_compLpL (E (J.pair t (basis N i)))]
      with e hp hn hr hm
    change E' (J.pair (mate t) (basis N i)) e = (M.compLpL 2 fibre (E (J.pair t (basis N i)))) e
    rw [hn, hr, hm, hp]
    exact (hpair _ _).symm
  have h := DFunLike.congr_fun hLR u
  change E' (internalMate x N u) = M.compLpL 2 fibre (E u) at h
  change ∀ᵐ e ∂fibre, E' (internalMate x N u) e = M (E u e)
  rw [h]
  exact M.coeFn_compLpL (E u)

variable [IsFiniteMeasure μ]

/-- Changing the clock sign mates the full occupied row and reverses the original momentum. -/
theorem row_mate (b : ℝ) (v : (OccupiedSynthesis.E c n a).E) :
    ∀ᵐ p ∂joint μ,
      row μ S (ordered x μ G) a.mate ha b (MovingCellMate.input v) p =
        mate (row μ S (ordered x μ G) a ha b v (reverseMomentum p)) := by
  let _ : MeasurableSpace x.H.E := borel _
  let _ : BorelSpace x.H.E := ⟨rfl⟩
  let ha' : floor n ≤ a.mate.scaleIndex ∧ a.mate.band.Nonempty := ha
  let L := row μ S (ordered x μ G) a.mate ha' b (MovingCellMate.input v)
  let R := row μ S (ordered x μ G) a ha b v
  let M := RowMate.mateOp x.θ.boundary.symmetry
  have hm : Measurable (fun p : JointIndex => M (R (reverseMomentum p))) :=
    M.continuous.measurable.comp ((Lp.stronglyMeasurable R).measurable.comp reverseMomentum.measurable)
  change ∀ᵐ p ∂joint μ, L p = M (R (reverseMomentum p))
  apply (OccupiedReindex.ae_joint_iff μ
    (measurableSet_eq_fun (Lp.stronglyMeasurable L).measurable hm).nullMeasurableSet).mpr
  filter_upwards [row_ae μ S (ordered x μ G) a.mate ha' b (MovingCellMate.input v),
    baseNeg_preserving.quasiMeasurePreserving.ae (row_ae μ S (ordered x μ G) a ha b v),
    baseNeg_preserving.quasiMeasurePreserving.ae (MovingCellMate.curry_input x (digits_pos _) v)]
    with z hL hR hC
  have hC' : curry x (MovingCellMate.input v) z =
      internalMate x (digits a.scaleIndex) (curry x v (baseNeg z)) := by
    apply lp.ext
    funext i
    rw [internalMate_apply]
    have hi := hC i
    change curry x (MovingCellMate.input v) (z.1,-(-z.2)) i =
      mate (curry x v (baseNeg z) i) at hi
    simpa only [neg_neg, Prod.mk.eta] using hi
  filter_upwards [hL, hR, extend_mate x μ G S hpair a ha (curry x v (baseNeg z))]
    with e hl hr he
  change L (e.1,z.1,e.2,z.2) = M (R (e.1,z.1,e.2,-z.2))
  change R (e.1,z.1,e.2,-z.2) =
    a.phase b z.1 • extend μ S (ordered x μ G) a ha (curry x v (baseNeg z)) e at hr
  have he' := (congrArg (fun u : (internal x.H (digits a.scaleIndex)).E =>
    extend μ S (ordered x μ G) a.mate ha' u e) hC').trans he
  let t := extend μ S (ordered x μ G) a ha (curry x v (baseNeg z)) e
  calc
    _ = a.mate.phase b z.1 • extend μ S (ordered x μ G) a.mate ha'
        (curry x (MovingCellMate.input v) z) e := hl
    _ = a.mate.phase b z.1 • mate t :=
      congrArg (fun y : x.H.E => a.mate.phase b z.1 • y) he'
    _ = M (a.phase b z.1 • t) := by
      rw [Cell.phase_mate]
      exact (M.map_smulₛₗ _ _).symm
    _ = _ := congrArg M hr.symm

end QG.Scalar.Binding.OccupiedChartMate
