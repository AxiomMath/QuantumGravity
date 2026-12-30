import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeExtension
import QG.Scalar.Integration.ClockLines.RegisteredLineFull
import QG.Scalar.Integration.ClockLines.RegisteredLineUnwind

/-! The assembled read at almost every age, and the precise condition
for evaluating a family of spatial representatives on the joint law. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Recognition
open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {μ : Measure Front.Fine} [IsFiniteMeasure μ]

local notation "ν" => (μ.prod (volume : Measure Space3))
local notation "release" => (μ.prod (volume : Measure (ℝ × Space3)))

/-- Equality first at Lebesgue almost every age and then in the entire
spatial multiplicity. -/
def AgeSections (μ : Measure Front.Fine) (v w : ReleaseIndex → completedHilbert.E) : Prop :=
  ∀ᵐ t : ℝ ∂volume, ∀ᵐ q : Front.Fine × Space3 ∂μ.prod (volume : Measure Space3),
    v (q.1,t,q.2) = w (q.1,t,q.2)

/-- For an already measured coefficient this identifies exactly the
regularity needed for a proposed right side on the literal product. -/
theorem AgeSections.joint_iff {v : Lp completedHilbert.E 2 release}
    {w : ReleaseIndex → completedHilbert.E} (h : AgeSections μ v w) :
    v =ᵐ[release] w ↔ AEStronglyMeasurable w release := by
  refine ⟨fun he => (Lp.aestronglyMeasurable v).congr he, fun hw => ?_⟩
  have hm : NullMeasurableSet {p | ¬v (lineAgeInsert p) = w (lineAgeInsert p)}
      ((volume : Measure ℝ).prod ν) :=
    ((Lp.aestronglyMeasurable v).nullMeasurableSet_eq_fun hw).compl.preimage
      (lineAgeInsert_preserving μ).quasiMeasurePreserving
  have he : ∀ᵐ p ∂(volume : Measure ℝ).prod ν, v (lineAgeInsert p) = w (lineAgeInsert p) := by
    rw [ae_iff, Measure.prod_apply₀ hm]
    calc
      _ = ∫⁻ _ : ℝ, 0 ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [h] with t ht
        exact ae_iff.mp ht
      _ = 0 := lintegral_zero
  filter_upwards [((lineAgeInsert_preserving μ).symm lineAgeInsert).quasiMeasurePreserving.ae he]
    with p hp
  simpa only [lineAgeInsert.apply_symm_apply] using hp

variable {Z : RegisteredClockBlocks} {j : ℕ} {c : Constants}
    {P : LineFlights (elementaryInputs c).witness Z.s}
    (A : Z.LineSource P μ j) (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (C : Spectrum completedHilbert)
    (R D : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3)))
    (hy : ∀ u, ∀ᵐ t : ℝ ∂volume,
      (fun q : Front.Fine × Space3 => A.fibre u (q.1,t,q.2)) =ᵐ[μ.prod (volume : Measure Space3)]
        ⇑(lineUnwind Z.s j C R D u t))

set_option quotPrecheck false

local notation "read" => (A.data g hg b).coefficient

private def unwindAt (s : Schedule) (i : ℕ) (t : ℝ) :
    completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν :=
  Real.sqrt (clockSpeed s i) •
    (R.comp (C.bounded (forward 1 (-t))) + forward 1 (-t) (r i) • D)

include hy in
/-- The actual two-phase read has full image before choosing a put
extension. Its constant pointwise norm follows from the source Gram. -/
theorem LineSource.unwound_full
    (onto : ∀ t, Set.range (fun u => lineUnwind Z.s j C R D u t) =
      (spatialSpace μ j : Set (Lp completedHilbert.E 2 ν))) :
    Set.range read = {v | completedMomentum (x := (elementaryInputs c).witness) μ j v} := by
  have hc := lineUnwind_continuous Z.s j C R D
  refine A.full g hg b _ hy onto hc (fun t => (unwindAt C R D Z.s j t).continuous) ?_
  intro u t
  let y := lineUnwind Z.s j C R D u
  let k := (clockSpeed Z.s j : ℂ) * (⟪u,u⟫_ℂ - ⟪A.negative u,A.negative u⟫_ℂ)
  have h : (fun t => ⟪y t,y t⟫_ℂ) =ᵐ[volume] fun _ => k := by
    filter_upwards [hy u, A.gram.gram u u] with t ht he
    refine Eq.trans ?_ he
    rw [L2.inner_def]
    exact integral_congr_ae (ht.mono fun _ hq => congrArg₂ (inner ℂ) hq.symm hq.symm)
  have he := Measure.eq_of_ae_eq h ((hc u).inner (hc u)) continuous_const
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact (congrArg Complex.re ((congrFun he t).trans (congrFun he 0).symm)).le

include hy in
/-- The physical read on every vector of the joined block, with the
original phase on R and the constant added energy on D. -/
theorem LineSource.age
    (Y : (Z.H j).E →L[ℂ] Lp completedHilbert.E 2 (volume : Measure ℝ))
    (hY : ∀ u a, Y ((Z.join j).pair u a) =ᵐ[volume] fun t => Z.line.Y a t • u)
    (v : (Z.H j).E) :
    ∀ᵐ t : ℝ ∂volume, lineAgeView μ (read v) t =
      lineUnwind Z.s j C R D (Y v (clockSpeed Z.s j * t)) t := by
  let W := (lineAgeView μ).toContinuousLinearMap.comp read
  let L := unwindAt C R D Z.s j
  refine lineAge_extension Z j W Y L ?_ v
  intro u a
  have hs : clockSpeed Z.s j ≠ 0 := by unfold clockSpeed gain r; positivity
  have hτ := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hs
  filter_upwards [lineAgeView_pair μ Z j (read ((Z.join j).pair u a)) a (A.fibre u)
    (lineUnwind Z.s j C R D u) (A.pair g hg b u a) (hy u), hτ.ae (hY u a)]
    with t ht hYt
  change Y ((Z.join j).pair u a) (clockSpeed Z.s j * t) = Z.line.Y a (clockSpeed Z.s j * t) • u at hYt
  rw [hYt, map_smul]
  exact ht

end QG.Scalar.Integration.RegisteredClockBlocks
