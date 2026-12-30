import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftOverlap
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains

/-! Both orientations of the multiplier windows from a single weak sum. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c}

def Enclosures (R : ShiftRows c) (X : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ B ≥ (1:ℝ), ∃ F : ℕ → Op completedHilbert,
    (∀ v w, HasSum (fun j => ⟪F j v,w⟫_ℂ) ⟪X v - v,w⟫_ℂ) ∧
    ∀ j v, Supported (base c) (F j v) (R.Window B j) ∧
      Supported (base c) ((F j).adjoint v) (R.Window B j)

private theorem window_annihilates {B : ℝ} {j : ℕ} (F : Op completedHilbert)
    (hAdj : ∀ w, Supported (base c) (F.adjoint w) (R.Window B j))
    {v : completedHilbert.E}
    (hv : Supported (base c) v (fun n k σ => ¬ R.Window B j n k σ)) : F v = 0 := by
  apply ext_inner_right ℂ
  intro w
  rw [← F.adjoint_inner_right, inner_zero_left]
  apply inner_eq_zero_of_wave_disjoint (x := base c)
  intro n
  filter_upwards [hv n, hAdj w n] with k hk hAdj σ hNZ
  by_contra hNZ'
  exact hk σ hNZ (hAdj σ hNZ')

theorem Enclosures.windows {X : Unitary completedHilbert completedHilbert}
    (h : R.Enclosures X) : R.WindowsOn X ∧ R.WindowsOn X.symm := by
  obtain ⟨B, hB, F, hSum, hSupport⟩ := h
  constructor
  · exact ⟨B, hB, F, hSum,
      fun j v hv => window_annihilates (F j) (fun w => (hSupport j w).2) hv,
      fun j v => (hSupport j v).1⟩
  · refine ⟨B, hB, fun j => (F j).adjoint, ?_, ?_, fun j v => (hSupport j v).2⟩
    · intro v w
      have hInner : ⟪v, X w - w⟫_ℂ = ⟪X.symm v - v, w⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left]
        simpa only [X.apply_symm_apply, X.inner_map_map] using
          congrArg (fun z : ℂ => z - ⟪v,w⟫_ℂ) (X.inner_map_map (X.symm v) w)
      have hConj := Complex.hasSum_conj'.mpr (hSum w v)
      simp only [inner_conj_symm] at hConj
      rw [hInner] at hConj
      exact hConj.congr_fun fun j => (F j).adjoint_inner_left w v
    · intro j v hv
      refine window_annihilates (F j).adjoint (fun w => ?_) hv
      rw [ContinuousLinearMap.adjoint_adjoint]
      exact (hSupport j w).1

end QG.Scalar.Dynamics.Radiation.ShiftRows
