import QG.Scalar.Integration.ClockLines.RegisteredLineGram
import QG.Scalar.Integration.ClockLines.RegisteredLineUnwindGram
import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

/-! Lift the two physical age orbits to a measurable read on the
release coordinates. The auxiliary finite measure serves only to
choose a representative. Every section identity uses Lebesgue age. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open Records.RotorFubini (productFubini ae_productFubini_coe)
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => (μ.prod (volume : Measure Space3))
local notation "release" => (μ.prod (volume : Measure (ℝ × Space3)))

private theorem age_read (y : ℝ → Lp completedHilbert.E 2 ν)
    (hc : Continuous y) (hb : ∀ t, ‖y t‖ ≤ ‖y 0‖) :
    ∃ f : ReleaseIndex → completedHilbert.E, StronglyMeasurable f ∧
      ∀ᵐ t : ℝ ∂volume, (fun p : Front.Fine × Space3 => f (p.1,t,p.2)) =ᵐ[ν] y t := by
  let _ : MeasurableSpace.CountablyGenerated (ℕ → ℂ) := inferInstance
  let _ : MeasurableSpace.CountablyGenerated (Bool × (ℕ → ℂ)) :=
    MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated Front.Fine := MeasurableSpace.instCountablyGeneratedProd
  let _ : MeasurableSpace.CountablyGenerated (Front.Fine × Space3) :=
    MeasurableSpace.instCountablyGeneratedProd
  obtain ⟨σ, finite, dominated, _⟩ :=
    exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  have h : MemLp y 2 σ := MemLp.of_bound hc.aestronglyMeasurable _ (ae_of_all _ hb)
  let C := productFubini (V := completedHilbert.E) σ ν
  let g := C.symm (h.toLp y)
  refine ⟨fun p => g (lineAgeInsert.symm p),
    (Lp.stronglyMeasurable g).comp_measurable lineAgeInsert.symm.measurable, ?_⟩
  have hg := ae_productFubini_coe g
  change ∀ᵐ t ∂σ, C (C.symm (h.toLp y)) t =ᵐ[ν] fun p => g (t,p) at hg
  rw [C.apply_symm_apply] at hg
  filter_upwards [dominated.ae_le hg, dominated.ae_le h.coeFn_toLp] with t ht hy
  rw [hy] at ht
  exact ht.symm

/-- The time-dependent optical coefficient follows from two
orthogonal partial isometries on the original and added spaces. -/
theorem exists_lineGram (Z : RegisteredClockBlocks) (j : ℕ)
    (C : Spectrum completedHilbert) (P A N : Op completedHilbert)
    (hP : IsStarProjection P) (hA : IsStarProjection A) (hN : IsStarProjection N)
    (sum : P + A + N = 1)
    (comm : ∀ t : ℝ, Commute (C.bounded (forward 1 (-t))) P)
    (R D : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
    (hR : ∀ v, ‖R v‖ = ‖P v‖) (hD : ∀ v, ‖D v‖ = ‖A v‖)
    (apart : ∀ u v, ⟪R u,D v⟫_ℂ = 0) :
    ∃ f : completedHilbert.E → ReleaseIndex → completedHilbert.E, Z.LineGram j μ N f ∧
      (∀ u, StronglyMeasurable (f u)) ∧
      ∀ u, ∀ᵐ t : ℝ ∂volume, (fun p : Front.Fine × Space3 => f u (p.1,t,p.2))
        =ᵐ[ν] ⇑(lineUnwind Z.s j C R D u t) := by
  have gram := lineUnwind_gram Z.s j C P A N hP hA hN sum comm R D hR hD apart
  let y := lineUnwind Z.s j C R D
  have bound (u : completedHilbert.E) (t : ℝ) : ‖y u t‖ ≤ ‖y u 0‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (congrArg Complex.re ((gram u u t).trans (gram u u 0).symm)).le
  choose f meas sectionEq using fun u => age_read μ (y u)
    (lineUnwind_continuous Z.s j C R D u) (bound u)
  refine ⟨f, ⟨hN, fun u => (meas u).aestronglyMeasurable, ?_, ?_⟩, meas, sectionEq⟩
  · intro u
    filter_upwards [sectionEq u] with t he
    exact (memLp_congr_ae he).mpr (Lp.memLp (y u t))
  · intro u v
    filter_upwards [sectionEq u, sectionEq v] with t hu hv
    refine Eq.trans ?_ (gram u v t)
    apply integral_congr_ae
    filter_upwards [hu, hv] with q h₁ h₂
    exact congrArg₂ (inner ℂ) h₁ h₂

end QG.Scalar.Integration.RegisteredClockBlocks
