import QG.Scalar.Fields.Slices.SliceSourcedSpacetime

/-! Joint reconstruction of a finite-parameter family of strong slices. -/

noncomputable section

open Set
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private decaySymbol decaySymbol_moment symbolOperator coordinates_joint_translate
  from QG.Scalar.Geometry.Flow.JointFields
open private assembled_slice_chart_value from QG.Scalar.Fields.Slices.SliceSourcedSpacetime

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048

private theorem translated_family_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} {f : E → Amp}
    (hf : ∀ t ∈ I, SmoothEnergy (f t)) (hz : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I)
    (m : ℕ) : ContDiffOn ℝ ∞
      (fun p : E × Space3 => coordinates m (DS.translate (-p.2) (f p.1))) (I ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro n
  let l := n + 2
  have hmod : ContDiff ℝ n (modulateSymbol (decaySymbol l)) :=
    modulateSymbol_contDiff n _ (fun j hj => ⟨1, zero_le_one, decaySymbol_moment l j hj⟩)
  have hleft : ContDiff ℝ n
      (fun p : E × Space3 => symbolOperator (modulateSymbol (decaySymbol l) p.2)) :=
    symbolOperator.contDiff.comp (hmod.comp contDiff_snd)
  have hright : ContDiffOn ℝ n (fun p : E × Space3 => coordinates (m + l) (f p.1)) (I ×ˢ univ) :=
    ((hz (m + l)).of_le (by simp)).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  apply (hleft.contDiffOn.clm_apply hright).congr
  intro p hp
  simpa only [neg_neg] using coordinates_joint_translate m l (hf p.1 hp.1 (m + l)) (-p.2)

/-- A family smooth in each weighted free coordinate reconstructs a
jointly smooth metric and scalar at every spatial point of the stationary
branch. The spatial translation acts on the same family and the same lift. -/
theorem stationarySlice_family_contDiffOn {c : Constants} (B : StationaryEnergy c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E} {f : E → Amp}
    (hf : ∀ t ∈ I, inBall B.radius (f t) ∧ SmoothEnergy (f t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I) :
    (∀ i j, ContDiffOn ℝ ∞ (fun p : E × Space3 =>
      liftMetric c (f p.1) (B.lift (f p.1)) p.2 i j) (I ×ˢ univ)) ∧
    ContDiffOn ℝ ∞ (fun p : E × Space3 => position (f p.1) sc p.2) (I ×ˢ univ) := by
  let U : Set (E × Space3) := I ×ˢ univ
  let q (p : E × Space3) := coordinates 2 (DS.translate (-p.2) (f p.1))
  let P (p : E × Space3) : FieldInput := (q p,B.w (q p))
  have hq : ContDiffOn ℝ ∞ q U := translated_family_coordinates (fun t ht => (hf t ht).2) hcoords 2
  have hqB : MapsTo q U (Metric.ball 0 B.radius) := by
    intro p hp
    apply reading_coordinates_ball B
    exact ⟨X_translate (hf p.1 hp.1).1.1 _, by rw [xNorm_translate]; exact (hf p.1 hp.1).1.2⟩
  have hW : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).contDiffAt.contDiffWithinAt
  have hP : ContDiffOn ℝ ∞ P U := hq.prodMk (hW.comp hq hqB)
  let ev : (Space3 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ 0
  constructor
  · intro i j
    apply (ev.contDiff.comp_contDiffOn ((assembledSlice_contDiff c i j).comp_contDiffOn hP)).congr
    intro p hp
    change liftMetric c (f p.1) (B.lift (f p.1)) p.2 i j = assembledSlice c (P p) i j 0
    have he := assembled_slice_chart_value c (smoothEnergy_translate (hf p.1 hp.1).2 (-p.2))
      (B.w (q p)) 0 i j
    change assembledSlice c (P p) i j 0 = _ at he
    rw [he]
    have hs : B.w (q p) = auxShift p.2 (B.w (coordinates 2 (f p.1))) :=
      B.graph_translate (hf p.1 hp.1).1 p.2
    rw [hs, realizeAux_shift, liftMetric_shift, zero_add]
    rfl
  · have hs : ContDiffOn ℝ ∞ (fun p : E × Space3 => strongReadingScalar (q p) 0) U :=
      (ev.comp strongReadingScalar).contDiff.comp_contDiffOn hq
    apply hs.congr
    intro p hp
    change position (f p.1) sc p.2 =
      strongReadingScalar (coordinates 2 (DS.translate (-p.2) (f p.1))) 0
    rw [strongReadingScalar_eq (smoothEnergy_translate (hf p.1 hp.1).2 (-p.2)),
      position_translate_neg, zero_add]

end QG.Scalar.Fields
