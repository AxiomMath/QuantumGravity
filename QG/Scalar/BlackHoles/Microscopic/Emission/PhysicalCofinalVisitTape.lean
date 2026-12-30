import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalFixedVisitPage
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalRetainedGaussian

/-! The original tape is filtered with the compact design of each key's dyad. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding total
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH (atExhaustion origin sourceEnd startTime)
open QG.Canonical.BH.IdleLaw (Chart Link Live Placement Sorted Table activeKey arrive stopped translatedOrbit)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference PhysicalShiftedWindow

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart D} {N : Link D L}

/-- Each original key is tested with its own dyad's compact design. -/
def dyadVisitRetainedKeys (Z : Sorted N Occ i h) (S : ℕ → CompactDesign)
    (radius b m cap : ℝ) : Finset (Live B) :=
  Z.settings.filter fun a => VisitRetained T i R (S a.val.1) radius b m cap a

theorem mem_dyadVisitRetainedKeys (Z : Sorted N Occ i h) (S : ℕ → CompactDesign)
    (radius b m cap : ℝ) (a : Live B) :
    a ∈ dyadVisitRetainedKeys Z S radius b m cap ↔
      a ∈ Z.settings ∧ VisitRetained T i R (S a.val.1) radius b m cap a :=
  Finset.mem_filter

/-- Measured arrival and source weight pay only the rejected original
keys, with the design always read from the matched key's dyad. -/
theorem dyadVisitLaunchWeight_excluded_le_of_arrive (Z : Sorted N Occ i h) (S : ℕ → CompactDesign)
    (radius b m cap : ℝ) {η ε τ sourceLoss arrivalLoss : ℝ}
    (harrive : arrive (T := T) Occ i h arrivalLoss ε)
    (hsource : 1 - sourceLoss ≤ (B.Y.μ (startTime B R) (visitBareLaunch Occ i h)).real
      (PhysicalArrival.sourceLabels B i R η))
    (hη : η ≤ 1) (hm : 0 ≤ m)
    (horigin : |origin B.Y i R / R ^ 3| + ε ≤ radius)
    (hscale : 7 * η + 8 * τ ≤ radius)
    (hupper : atExhaustion B.pair F i + ε ≤ 2 * (1 - η))
    (hlower : m * (1 + η) ≤ atExhaustion B.pair F i - ε)
    (hdesign : ∀ a ∈ Z.settings, |a.val.2.1 / R - 1| ≤ η →
      |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε →
      let P := T.atKey a
      P.d.ε ≤ τ ∧ VisitDesignFit (S a.val.1) P ∧ P.d.x₀ + 2 * (S a.val.1).margin ≤ b ∧
        ∀ z ∈ Icc b m, z ^ 2 * mainMassRate P.d F z ≤ cap) :
    visitLaunchWeight L Occ i h (Z.settings \ dyadVisitRetainedKeys Z S radius b m cap) ≤
      sourceLoss + arrivalLoss := by
  let μ := B.Y.μ (startTime B R) (visitBareLaunch Occ i h)
  let : IsFiniteMeasure μ := (B.Y.actualLaw (startTime B R) (visitBareLaunch Occ i h)).1
  have hket : ‖ket (0 : Fin 3)‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℂ).norm_eq_one 0
  have hnorm : ‖visitBareLaunch Occ i h‖ = 1 :=
    (((Occ.cols i R h).atTime (startTime B R)).norm_map _).trans hket
  have huniv : μ.real univ ≤ 1 := by
    simpa only [hnorm, one_pow] using (B.Y.actualLaw (startTime B R) (visitBareLaunch Occ i h)).2.1
  let C : Set Tag := {l | |BH.total l / R - 1| ≤ η}
  have hC : MeasurableSet C := by
    have hfun : Measurable (fun l : Tag => |BH.total l / R - 1|) := by unfold BH.total; fun_prop
    exact measurableSet_le hfun measurable_const
  have hmass : 1 - sourceLoss ≤ μ.real C := hsource.trans
    (measureReal_mono (fun l (hl : l ∈ PhysicalArrival.sourceLabels B i R η) => hl.2.2.2.1))
  let A : Set Tag := {l | selected l ∧ active R l.1 ∧ ∃ hk : activeKey B (key l),
    let P := T.atKey ⟨key l, hk⟩
    |opens (key l) / R ^ 3 - sourceEnd B.pair i| +
      |stopped B (key l) / R - (1 - atExhaustion B.pair F i)| +
      |mass (key l) P.initial / R - atExhaustion B.pair F i| ≤ ε ∧
    Real.log P.orient ≤ R ^ 2 * (QG.Canonical.BH.oldEntropy B.pair F i (sourceEnd B.pair i) + ε)}
  have harr : 1 - arrivalLoss ≤ μ.real A := harrive.2.2 (ket 0) hket
  have hG : 1 - (sourceLoss + arrivalLoss) ≤ μ.real (A ∩ C) := by
    have hsum := measureReal_union_add_inter (μ := μ) (s := A) hC
    have hunit := (measureReal_mono (μ := μ) (subset_univ (A ∪ C))).trans huniv
    linarith only [hsum, hunit, harr, hmass]
  let K := Z.settings \ dyadVisitRetainedKeys Z S radius b m cap
  change visitLaunchWeight L Occ i h K ≤ sourceLoss + arrivalLoss
  apply visit_launch_excluded_le L K (fun a _ => a.property.1.1) _ hnorm.le hG
  apply Set.disjoint_left.mpr
  intro l hl hk
  change key l ∈ ↑(K.image Subtype.val) at hk
  obtain ⟨a, ha, hkey⟩ := Finset.mem_image.mp hk
  obtain ⟨hset, hnot⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨⟨_, _, hlive, hdates, _⟩, htotal⟩ := hl
  have he : (⟨key l, hlive⟩ : Live B) = a := Subtype.ext hkey.symm
  change |opens (key l) / R ^ 3 - sourceEnd B.pair i| +
    |stopped B (key l) / R - (1 - atExhaustion B.pair F i)| +
    |mass (key l) (T.atKey ⟨key l, hlive⟩).initial / R - atExhaustion B.pair F i| ≤ ε at hdates
  rw [he, ← hkey] at hdates
  have htotal' : |a.val.2.1 / R - 1| ≤ η := by
    change |(key l).2.1 / R - 1| ≤ η at htotal
    rwa [← hkey] at htotal
  have hentry : |mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i| ≤ ε := by
    linarith only [hdates, abs_nonneg (opens a.val / R ^ 3 - sourceEnd B.pair i),
      abs_nonneg (stopped B a.val / R - (1 - atExhaustion B.pair F i))]
  have hdate : |opens a.val / R ^ 3 - sourceEnd B.pair i| ≤ ε := by
    linarith only [hdates, abs_nonneg (mass a.val (T.atKey a).initial / R - atExhaustion B.pair F i),
      abs_nonneg (stopped B a.val / R - (1 - atExhaustion B.pair F i))]
  obtain ⟨hτ, hfit, hcut, hcap⟩ := hdesign a hset htotal' hentry
  exact hnot ((mem_dyadVisitRetainedKeys Z S radius b m cap a).mpr
    ⟨hset, visitRetained_of_arrival_errors T i (S a.val.1) a ((zero_lt_one.trans Occ.floor).trans_le h)
      hη hm hdate htotal' hentry horigin hscale hupper hlower hτ hfit hcut hcap⟩)

/-- The installed orbit carries the omitted weight for the same
key-indexed filter, at the original collection date. -/
theorem dyadVisitRetained_bareWeight_le (Z : Sorted N Occ i h)
    (S : ℕ → CompactDesign) (radius b m cap : ℝ) {loss err : ℝ}
    (he : 0 ≤ err) (ht : startTime B R ≤ Z.col)
    (hOrbit : translatedOrbit D Occ i h Z.col err 0 (ket 0))
    (hlaunch : visitLaunchWeight L Occ i h (Z.settings \ dyadVisitRetainedKeys Z S radius b m cap) ≤ loss) :
    (∑ a ∈ Z.settings \ dyadVisitRetainedKeys Z S radius b m cap, Z.bareWeight a) ≤
      (Real.sqrt loss + err) ^ 2 := by
  let K := Z.settings \ dyadVisitRetainedKeys Z S radius b m cap
  have hK := visitTranslatedWeight_eq_launch Z K Finset.sdiff_subset ht
  exact (excluded_bareWeight_le_opened Z (dyadVisitRetainedKeys Z S radius b m cap)).trans
    (visit_opened_sum_le_of_translatedOrbit Z K he hOrbit (hK.trans_le hlaunch))

end QG.Scalar.Microscopic.PhysicalCutCenter
