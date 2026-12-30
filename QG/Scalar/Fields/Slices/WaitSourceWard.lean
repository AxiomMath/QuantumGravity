import QG.Scalar.Fields.Slices.SourceWard
import QG.Scalar.Fields.Slices.Source
import QG.Scalar.Geometry.Dirichlet.Weighted
import QG.Canonical.RegularPoint

/-! Complete-source gauge invariance on the actual two-sided development. -/

noncomputable section

open Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry (zeroSource_margins)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {d : History} {i : ℕ}

/-- The reconstructed metric on the open signed wait is symmetric and has
negative determinant everywhere, with the same solved lapse and shift. -/
theorem actualWait_metric_regularity (hd : Canonical.Regular e d) (hi : i < d.length) :
    let I := interior d i
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    ContDiffOn ℝ 1 g (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ 1 φ (Prod.fst ⁻¹' I) ∧
      ∀ p : Four, p.1 ∈ I → (g p).IsSymm ∧ (g p).det < 0 := by
  obtain ⟨δ, hδ, hs, _,hI, hrec, _⟩ := e.regularOpening hd hi
  obtain ⟨U, hU, hsub, hfields⟩ := hrec.smooth
  have hDate {p : Four} (hp : p.1 ∈ interior d i) : p.1 ∈ U :=
    hsub (Ioo_subset_Icc_self (hI hp))
  have hOpen : IsOpen (U ×ˢ (univ : Set Space3)) := hU.prod isOpen_univ
  refine ⟨?_,?_,?_⟩
  · intro p hp
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_metric_iff.mpr
    intro a b
    exact ((hfields.metric c a b).of_le (by simp)).contDiffAt
      (hOpen.mem_nhds ⟨hDate hp,mem_univ _⟩)
  · exact (hfields.scalar.of_le (by simp)).mono (fun p hp => ⟨hDate hp,mem_univ _⟩)
  · intro p hp
    have hy := segment_branch e hd hi hp
    have hz := (e.constrained _ hy.ball hy.smooth).1
    have hr := Canonical.Energy.regularPoint_of_stationary hz hy.smooth
    have hm := zeroSource_margins (hr.positive p.2) (hr.lapse p.2)
    have hdet : (Canonical.waitMetric e d i p).det < 0 := by
      simpa only [Canonical.waitMetric,metricPath,Pi.zero_apply,add_zero] using hm.2
    have hsym : (Canonical.waitMetric e d i p).IsSymm := by
      change (assemble (spatialMetric c (Canonical.segment e d i p.1)
        (e.lift (Canonical.segment e d i p.1)) p.2)
          (1 + (e.lift (Canonical.segment e d i p.1)).2.1 p.2)
          (fun k => (e.lift (Canonical.segment e d i p.1)).2.2 k p.2)).IsSymm
      apply Matrix.IsSymm.ext
      intro a b
      refine Fin.cases ?_ (fun j => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) b
      · rfl
      · rfl
      · rfl
      · change spatialMetric c (Canonical.segment e d i p.1) (e.lift (Canonical.segment e d i p.1)) p.2 k j =
          spatialMetric c (Canonical.segment e d i p.1) (e.lift (Canonical.segment e d i p.1)) p.2 j k
        exact (hr.positive p.2).isHermitian.eq |> fun he => by
          simpa only [Canonical.Energy.data, QG.Geometry.Fields.metric, Canonical.Energy.potentials, spatialMetric, Matrix.conjTranspose_apply, star_trivial] using
            (congrArg (fun M : Mat3 => M k j) he).symm
    exact ⟨hsym,hdet⟩

/-- Complete sources on the actual wait annihilate gauge corrections,
including for waits stored with the backward orientation. -/
theorem actualWait_completeSource_movePoints (hd : Canonical.Regular e d)
    (hi : i < d.length) {J v : Source} {X : Four → Four}
    (hJ : CompleteSource (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J)
    (hv : ContinuousOn v.1 (Prod.fst ⁻¹' interior d i))
    (hw : ContinuousOn v.2 (Prod.fst ⁻¹' interior d i))
    (hX : ContDiffOn ℝ 1 X (Prod.fst ⁻¹' interior d i)) :
    sourcePair (Canonical.waitMetric e d i) J
      (Null.movePoints (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) v X) =
      sourcePair (Canonical.waitMetric e d i) J v := by
  obtain ⟨hg,hφ,hr⟩ := actualWait_metric_regularity hd hi
  have hI : IsOpen (interior d i) := by
    change IsOpen (Set.uIoo 0 (waitTime d i))
    rw [Set.uIoo_eq_union]
    exact isOpen_Ioo.union isOpen_Ioo
  exact completeSource_movePoints hI hJ hg hφ hr hv hw hX

end QG.Scalar.Fields
