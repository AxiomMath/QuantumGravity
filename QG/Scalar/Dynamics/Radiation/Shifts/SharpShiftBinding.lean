import QG.Scalar.Dynamics.Radiation.Shifts.ShiftSeries
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

/-! The two multiplier faces of the assigned binding head strips. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness
open QG.Canonical.BodyPlacement QG.Canonical.BindingRanges
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open QG.Scalar.Binding.BindingChainAssembly (assigned_head assigned_head_sum first_head stripProjection)
open private head_source strip_below_fixed strip_project from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins

theorem binding_series {c : Constants} (R : ShiftRows c) {b : Radius} {p : Body.Calibration b}
    {j : ℕ} {G : QG.Scalar.Binding.FixedCompression.Inputs p (elementaryInputs c).witness j}
    (A : QG.Scalar.Binding.BindingChainAssembly.Inputs G) (P : Unitary completedHilbert completedHilbert)
    (idx : ℕ → ℕ) {B₀ : ℝ} (hB : 1 ≤ B₀)
    (hf : ∀ m v, Supported (base c) (P (A.first.level 0 m v)) (R.Window B₀ (idx m)))
    (ha : ∀ m i v, Supported (base c) (P (A.assigned.level 0 (m,i) v)) (R.Window B₀ (idx m))) :
    let head : Op completedHilbert := A.head
    R.Series (unitaryOp P * head * unitaryOp P.symm) := by
  intro head
  let fixed : Op completedHilbert := G.fixed
  let first (m : ℕ) : Op completedHilbert := A.first.level 0 m
  let assigned (z : ℕ × ℕ) : Op completedHilbert := A.assigned.level 0 z
  let strip (z : ℕ × ℕ) : Op completedHilbert := stripProjection G z.1 z.2
  let cut (i : ℕ) : Op completedHilbert := (QG.Scalar.Binding.FixedCompression.spectrum G).P (stripWindow i)
  let F (z : ℕ × ℕ) : Op completedHilbert :=
    (unitaryOp P).comp ((head.comp (strip z)).comp (unitaryOp P.symm))
  have hSource : head.adjoint * head = fixed := head_source A
  have hFixed : head * fixed = head :=
    (QG.Scalar.Binding.BindingCompletion.head_laws G.fixed A.head (fixedProjection G) A.headNorm).1
  have hHeadOnImage : (head * head.adjoint) * head = head := by
    rw [mul_assoc, hSource, hFixed]
  have hAssigned (m i : ℕ) : assigned (m, i) * head = head * strip (m, i) := by
    have hLevel : assigned (m, i) = head * strip (m, i) * head.adjoint := assigned_head A m i
    have hBelow : strip (m, i) * fixed = strip (m, i) := strip_below_fixed (G := G) m i
    calc
      _ = head * (strip (m, i) * (head.adjoint * head)) := by rw [hLevel]; simp only [mul_assoc]
      _ = _ := by rw [hSource, hBelow]
  have hTerm (z : ℕ × ℕ) (v : completedHilbert.E) :
      F z v = P (assigned z (head (P.symm v))) := by
    obtain ⟨m, i⟩ := z
    change P ((head * strip (m, i)) (P.symm v)) = P ((assigned (m, i) * head) (P.symm v))
    rw [hAssigned]
  have hStripAdj (m i : ℕ) : (strip (m, i)).adjoint = first m * cut i := by
    have hSelf : (strip (m, i)).adjoint = strip (m, i) :=
      (strip_project (G := G) m i).isSelfAdjoint.adjoint_eq
    rw [hSelf]
    let row : Op completedHilbert := G.fixedRow m
    have hFirst : first m = row := first_head A m
    change cut i * row = first m * cut i
    rw [hFirst]
    exact (QG.Scalar.Binding.FixedCompression.blockSpectral G m (show MeasurableSet (stripWindow i) from
      measurableSet_Ico)).eq.symm
  refine ⟨B₀, hB, ℕ × ℕ, fun z => idx z.1, F, ?_, ?_⟩
  · intro v w
    have hSum := (assigned_head_sum A (head (P.symm v))).mapL (unitaryOp P)
    change HasSum (fun z => P (assigned z (head (P.symm v))))
      (P (((head * head.adjoint) * head) (P.symm v))) at hSum
    rw [hHeadOnImage] at hSum
    have hPlaced : HasSum (fun z => F z v) (P (head (P.symm v))) :=
      hSum.congr_fun (fun z => hTerm z v)
    change HasSum (fun z => ⟪F z v,w⟫_ℂ) ⟪P (head (P.symm v)),w⟫_ℂ
    simpa only [innerSL_apply_apply, inner_conj_symm] using
      Complex.hasSum_conj'.mpr ((innerSL ℂ w).hasSum hPlaced)
  · rintro ⟨m, i⟩ v
    constructor
    · rw [hTerm]
      exact ha m i _
    · have hPAdj : (unitaryOp P).adjoint = unitaryOp P.symm := P.adjoint_eq_symm
      have hPSymmAdj : (unitaryOp P.symm).adjoint = unitaryOp P := P.symm.adjoint_eq_symm
      simp only [F, adjoint_comp, hPAdj, hPSymmAdj, hStripAdj, comp_apply, mul_apply_eq_comp]
      exact hf m _

end QG.Scalar.Dynamics.Radiation.ShiftRows
