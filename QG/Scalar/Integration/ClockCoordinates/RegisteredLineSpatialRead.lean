import QG.Scalar.Integration.ClockCoordinates.RegisteredLineReferenceRows
import QG.Boson.Completion

/-! The spatial read on the countable partition of the original fine labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Integration.RegisteredLineReference

open private grid grid_countable from QG.Scalar.Integration.ClockCoordinates.RegisteredLineReferenceRows

set_option autoImplicit false

/-- Eligible mass and delay on one dyad. -/
abbrev SpatialKey (s : Schedule) (j : ℕ) := {p : ℝ × ℝ // Eligible s j p.1 p.2}

instance spatialKey_countable (s : Schedule) (j : ℕ) : Countable (SpatialKey s j) :=
  ((grid_countable s j).mono (show {p | Eligible s j p.1 p.2} ⊆ grid s j
    from fun _ hp => hp.1)).to_subtype

private def dyad (j : ℕ) : Set (Front.Fine × Space3) := {q | q.1.1.1 = j}

private theorem dyad_measurable (j : ℕ) : MeasurableSet (dyad j) :=
  measurableSet_eq_fun (by fun_prop) measurable_const

/-- The fine-label cell at the given dyad, mass and delay, including all spatial coordinates. -/
def spatialCell (j : ℕ) (b z : ℝ) : Set (Front.Fine × Space3) :=
  {q | q.1.1.1 = j ∧ BH.total q.1.1 = b ∧ q.1.1.2.2.1 = z}

private theorem spatialCell_measurable (j : ℕ) (b z : ℝ) :
    MeasurableSet (spatialCell j b z) := by
  refine (dyad_measurable j).inter ?_
  exact (measurableSet_eq_fun (by unfold BH.total; fun_prop) measurable_const).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)

variable (s : Schedule) (j : ℕ) (μ : Measure Front.Fine)

local notation "ν" => μ.prod (volume : Measure Space3)

/-- The actual product measure splits into the eligible cells and the complement of the dyad. -/
private theorem spatial_partition
    (hμ : ∀ᵐ q ∂μ, Eligible s q.1.1 (BH.total q.1) q.1.2.2.1) :
    ν = (ν).restrict (dyad j)ᶜ +
      Measure.sum fun k : SpatialKey s j => (ν).restrict (spatialCell j k.val.1 k.val.2) := by
  let C (k : SpatialKey s j) := spatialCell j k.val.1 k.val.2
  have hdis : Pairwise fun k l => Disjoint (C k) (C l) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    rintro q ⟨_, hb, hz⟩ ⟨_, hb', hz'⟩
    exact hkl (Subtype.ext (Prod.ext (hb.symm.trans hb') (hz.symm.trans hz')))
  have hcover : (⋃ k, C k) =ᵐ[ν] dyad j := by
    have hprod : ∀ᵐ q ∂ν, Eligible s q.1.1.1 (BH.total q.1.1) q.1.1.2.2.1 :=
      Measure.quasiMeasurePreserving_fst.ae hμ
    filter_upwards [hprod] with q hq
    apply propext
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      exact hk.1
    · intro h
      have hj : q.1.1.1 = j := h
      let k : SpatialKey s j := ⟨(BH.total q.1.1, q.1.1.2.2.1), hj ▸ hq⟩
      exact mem_iUnion.mpr ⟨k, hj, rfl, rfl⟩
  rw [← Measure.restrict_iUnion hdis (fun k => spatialCell_measurable j k.val.1 k.val.2),
    Measure.restrict_congr_set hcover, Measure.restrict_compl_add_restrict (dyad_measurable j)]

variable (T : ℝ → ℝ → Op completedHilbert)
  (L : ℝ → ℝ → completedHilbert.E →ₗ[ℂ] (Front.Fine × Space3 → completedHilbert.E))

/-- Evaluate the original spatial column at the key recorded on the fine label. -/
def spatialRead (u : completedHilbert.E) (q : Front.Fine × Space3) : completedHilbert.E :=
  if q.1.1.1 = j then
    L (BH.total q.1.1) q.1.1.2.2.1 (T (BH.total q.1.1) q.1.1.2.2.1 u) q
  else 0

private theorem spatialRead_restrict (b z : ℝ) (u : completedHilbert.E) :
    spatialRead j T L u =ᵐ[(ν).restrict (spatialCell j b z)] L b z (T b z u) := by
  filter_upwards [ae_restrict_mem (spatialCell_measurable j b z)] with q hq
  rcases hq with ⟨hj, hb, hz⟩
  simp only [spatialRead, hj, ite_true, hb, hz]

private theorem spatialRead_zero (u : completedHilbert.E) :
    spatialRead j T L u =ᵐ[(ν).restrict (dyad j)ᶜ] fun _ => 0 := by
  filter_upwards [ae_restrict_mem (dyad_measurable j).compl] with q hq
  exact ite_eq_right hq

private theorem spatialRead_aestronglyMeasurable
    (hμ : ∀ᵐ q ∂μ, Eligible s q.1.1 (BH.total q.1) q.1.2.2.1) (u : completedHilbert.E)
    (hrow : ∀ k : SpatialKey s j, MemLp (L k.val.1 k.val.2 (T k.val.1 k.val.2 u)) 2 ν) :
    AEStronglyMeasurable (spatialRead j T L u) ν := by
  rw [spatial_partition s j μ hμ, aestronglyMeasurable_add_measure_iff,
    aestronglyMeasurable_sum_measure_iff]
  refine ⟨aestronglyMeasurable_const.congr (spatialRead_zero j μ T L u).symm, fun k => ?_⟩
  exact (hrow k).aestronglyMeasurable.restrict.congr (spatialRead_restrict j μ T L _ _ u).symm

end QG.Scalar.Integration.RegisteredLineReference
