import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftWindows

/-! Both multiplier faces of a sum of corrections. The price index can
repeat across arbitrarily many depths on the same bank. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement QG.Witness
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace ShiftRows

variable {c : Constants} {R : ShiftRows c} {T : Op completedHilbert}

/-- Each summand and its adjoint take values on the same multiplier set. -/
def Series (R : ShiftRows c) (T : Op completedHilbert) : Prop :=
  ∃ B ≥ (1 : ℝ), ∃ (ι : Type) (idx : ι → ℕ) (F : ι → Op completedHilbert),
    (∀ v w, HasSum (fun i => ⟪F i v,w⟫_ℂ) ⟪T v,w⟫_ℂ) ∧
    ∀ i v, Supported (base c) (F i v) (R.Window B (idx i)) ∧
      Supported (base c) ((F i).adjoint v) (R.Window B (idx i))

theorem Series.adjoint (h : R.Series T) : R.Series T.adjoint := by
  obtain ⟨B,hB,ι,idx,F,hSum,hSupp⟩ := h
  refine ⟨B,hB,ι,idx,fun i => (F i).adjoint,?_,?_⟩
  · intro v w
    have hConj := Complex.hasSum_conj'.mpr (hSum w v)
    simp only [inner_conj_symm] at hConj
    rw [T.adjoint_inner_left]
    exact hConj.congr_fun fun i => (F i).adjoint_inner_left w v
  · intro i v
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact (hSupp i v).symm

end ShiftRows

end QG.Scalar.Dynamics.Radiation
