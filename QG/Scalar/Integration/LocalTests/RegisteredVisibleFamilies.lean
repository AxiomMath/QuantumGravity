import QG.Scalar.Integration.LocalTests.RegisteredVisibleJoin
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSlices
import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.Gram

/-! The finite tensor approximants in `sp:I:qu:hidden-test`. The visible phase is always
the original free phase. The hidden factor may depend on time, with a single norm bound. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel Boson Fields Scattering Recognition QG.Scalar.Microscopic.BandFockProduct
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

def visibleFamilies (c : Constants) {V : Set Space3} (hV : MeasurableSet V) :
    Submodule ℂ (ℝ → completedHilbert.E) :=
  Submodule.span ℂ {u | ∃ (v : (base c).H.E) (w : ℝ → (base c).H.E)
    (hv : InRegion (base c) Vᶜ v) (hw : ∀ t, InRegion (base c) V (w t)),
    (∃ C : ℝ, ∀ t, ‖w t‖ ≤ C) ∧ u = fun t => join hV (inRegion_free hv t) (hw t)}

variable {c : Constants} {V : Set Space3} {v : (base c).H.E} {w : ℝ → (base c).H.E}

theorem visible_mem (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : ∀ t, InRegion (base c) V (w t)) (hb : ∃ C : ℝ, ∀ t, ‖w t‖ ≤ C) :
    (fun t => join hV (inRegion_free hv t) (hw t)) ∈ visibleFamilies c hV :=
  Submodule.subset_span ⟨v, w, hv, hw, hb, rfl⟩

theorem visible_bounded {hV : MeasurableSet V} (u : ℝ → completedHilbert.E)
    (hu : u ∈ visibleFamilies c hV) : ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C := by
  unfold visibleFamilies at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, w, hv, hw, ⟨C, hC⟩, rfl⟩ := hu
    refine ⟨‖v‖ * C, fun t => ?_⟩
    change ‖join hV (inRegion_free hv t) (hw t)‖ ≤ ‖v‖ * C
    rw [join_norm, free_norm (x := base c)]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)
  | zero => exact ⟨0, fun _ => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨C, hC⟩ := hu
    obtain ⟨D, hD⟩ := hv
    exact ⟨C + D, fun t => (norm_add_le (u t) (v t)).trans (add_le_add (hC t) (hD t))⟩
  | smul z u _ hu =>
    obtain ⟨C, hC⟩ := hu
    refine ⟨‖z‖ * C, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (norm_nonneg z)

/-- The density argument uses the same approximating vector at every time. -/
theorem visible_free (c : Constants) (hV : MeasurableSet V) (out : Bool) (v : (base c).H.E) :
    (fun t => (base c).F.free t v) ∈ fieldClose out (visibleFamilies c hV) := by
  intro ε hε
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp (join_dense (x := base c) hV v) ε hε
  refine ⟨fun t => (base c).F.free t u, ?_, .of_forall fun t => ?_⟩
  · change u ∈ Submodule.span ℂ _ at hu
    clear hdist
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, b, ha, hb, rfl⟩ := hu
      simp_rw [join_free]
      exact visible_mem hV ha (fun t => inRegion_free hb t)
        ⟨‖b‖, fun t => (free_norm (x := base c) t b).le⟩
    | zero =>
      simp only [map_zero]
      exact (visibleFamilies c hV).zero_mem
    | add u w _ _ hu hw =>
      simp only [map_add]
      exact (visibleFamilies c hV).add_mem hu hw
    | smul z u _ hu =>
      simp only [map_smul]
      exact (visibleFamilies c hV).smul_mem z hu
  · change ‖(base c).F.free t v - (base c).F.free t u‖ ≤ ε
    rw [← map_sub, free_norm (x := base c), ← dist_eq_norm]
    exact hdist.le

theorem visible_project_free (c : Constants) (A : ShellObservable ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (v : (base c).H.E) (t : ℝ) :
    (A.spectral completedSectors).P S ((base c).F.free t v) =
      (base c).F.free t ((A.spectral completedSectors).P S v) := by
  have h : Commute ((A.spectral completedSectors).P S) ((base c).F.free t : Op completedHilbert) := by
    apply bounded_commutes_of_events (base c).F.energy _ _ (forwardBB c.hbar t)
    intro T hT
    rw [(base c).F.totalEnergy T hT]
    exact shell_commute completedSectors A (ShellObservable.charge c.hbar) hS (measurable_fst hT)
  exact DFunLike.congr_fun h.eq v

theorem visible_slice_mem (hV : MeasurableSet V) (hv : InRegion (base c) Vᶜ v)
    (hw : ∀ t, InRegion (base c) V (w t)) (hb : ∃ C : ℝ, ∀ t, ‖w t‖ ≤ C)
    (A B : ShellObservable ℝ) {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (fun t => join hV (inRegion_project (inRegion_free hv t) A hS) (inRegion_project (hw t) B hT))
      ∈ visibleFamilies c hV := by
  obtain ⟨C, hC⟩ := hb
  have hEq (t : ℝ) :
      join hV (inRegion_project (inRegion_free hv t) A hS) (inRegion_project (hw t) B hT) =
      join hV (inRegion_free (inRegion_project hv A hS) t) (inRegion_project (hw t) B hT) := by
    congr 1
    exact visible_project_free c A hS v t
  simp_rw [hEq]
  exact visible_mem hV (inRegion_project hv A hS) (fun t => inRegion_project (hw t) B hT)
    ⟨C, fun t => ((fromSpectral (B.spectral completedSectors)).contract hT _).trans (hC t)⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
