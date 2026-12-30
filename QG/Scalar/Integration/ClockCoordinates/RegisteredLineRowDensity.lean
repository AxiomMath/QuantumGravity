import QG.Scalar.Integration.ClockCoordinates.RegisteredLineReference
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialRead
import QG.Scalar.BlackHoles.Binding.Occupation.NativeRows
import QG.Witness.Elementary

/-! Transport the original full spatial rows to the common native reference. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Witness

namespace QG.Scalar.Integration.RegisteredLineReference

open QG.Scalar.Binding.NativeAmbient (Row encode)
open private row_ae from QG.Scalar.BlackHoles.Binding.Occupation.NativeAmbient

set_option autoImplicit false

variable {c : Constants} {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)
  (s : Schedule) (j : ℕ) (σ : ℕ → ℝ → ℝ → Measure Row)
  (hσ : ∀ j b z, Eligible s j b z → SFinite (σ j b z))

local notation "ρ" => (fun (i : ℕ) (b z : ℝ) => Measure.map (encode i b z) (σ i b z))
local notation "μ" => measure L enter s σ hσ

private theorem encoded_cell (b z : ℝ) :
    ∀ᵐ q ∂(ρ j b z).prod (volume : Measure Space3), q ∈ spatialCell j b z := by
  let A : Set Tag := {l | l.1 = j ∧ BH.total l = b ∧ l.2.2.1 = z}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      ((measurableSet_eq_fun (by unfold BH.total; fun_prop) measurable_const).inter
        (measurableSet_eq_fun (by fun_prop) measurable_const))
  have hlabel : ∀ᵐ q ∂ρ j b z, q.1 ∈ A := row_ae σ hA fun _ => ⟨rfl, rfl, rfl⟩
  exact Measure.quasiMeasurePreserving_fst.ae hlabel

variable (S : QG.Canonical.SpatialInput.Residual (elementaryInputs c).witness)
  (T : ℝ → ℝ → Op completedHilbert)
  (hρ : ∀ k : SpatialKey s j,
    SigmaFinite ((σ j k.val.1 k.val.2).map (encode j k.val.1 k.val.2)))
  (hraw : ∀ (k : SpatialKey s j) (u : completedHilbert.E),
    let f := S.full j k.val.1 k.val.2 (T k.val.1 k.val.2 u)
    let ρrow := (σ j k.val.1 k.val.2).map (encode j k.val.1 k.val.2)
    let ν := ρrow.prod (volume : Measure Space3)
    MemLp f 2 ν ∧ (∫ q, ‖f q‖ ^ 2 ∂ν) = ‖T k.val.1 k.val.2 u‖ ^ 2)

include hρ hraw in
/-- On each eligible cell, half-density transport gives the three spatial row premises. -/
theorem spatialCLM_rowDensity (k : SpatialKey s j) (u : completedHilbert.E) :
    let f := (QG.Scalar.Binding.NativeRows.residual S ρ μ).full j k.val.1 k.val.2 (T k.val.1 k.val.2 u)
    let ν := (μ).prod (volume : Measure Space3)
    MemLp f 2 ν ∧
      (∀ᵐ q ∂ν, f q ≠ 0 → q ∈ spatialCell j k.val.1 k.val.2) ∧
      (∫ q, ‖f q‖ ^ 2 ∂ν) = ‖T k.val.1 k.val.2 u‖ ^ 2 := by
  let b := k.val.1
  let z := k.val.2
  let v := T b z u
  let g : Front.Fine × Space3 → completedHilbert.E := S.full j b z v
  let f : Front.Fine × Space3 → completedHilbert.E := (QG.Scalar.Binding.NativeRows.residual S ρ μ).full j b z v
  let ν := (μ).prod (volume : Measure Space3)
  let νrow := (ρ j b z).prod (volume : Measure Space3)
  change MemLp f 2 ν ∧ (∀ᵐ q ∂ν, f q ≠ 0 → q ∈ spatialCell j b z) ∧
    (∫ q, ‖f q‖ ^ 2 ∂ν) = ‖v‖ ^ 2
  have : SigmaFinite (ρ j b z) := hρ k
  have hdom : ρ j b z ≪ μ := row_dominated L enter s σ hσ k.property
  have hg : MemLp g 2 νrow := (hraw k u).1
  have hEq : QG.Scalar.Binding.NativeDensity.J completedHilbert hdom (hg.toLp g) =ᵐ[ν] f :=
    QG.Scalar.Binding.NativeRows.J_toLp_ae completedHilbert hdom hg
  refine ⟨(memLp_congr_ae hEq).mp (Lp.memLp _), ?_, ?_⟩
  · filter_upwards [QG.Scalar.Binding.NativeDensity.ae_of_density_ne_zero hdom (encoded_cell j σ b z)] with q hq hn
    apply hq
    intro hz
    apply hn
    change (QG.Scalar.Binding.NativeRows.multiplier (ρ j b z) μ q.1 : ℂ) • g q = 0
    simp [QG.Scalar.Binding.NativeRows.multiplier, hz]
  · calc
      (∫ q, ‖f q‖ ^ 2 ∂ν) = ∫ q, ‖QG.Scalar.Binding.NativeDensity.J completedHilbert hdom (hg.toLp g) q‖ ^ 2 ∂ν := by
        apply integral_congr_ae
        exact hEq.symm.mono fun _ hq => congrArg (fun a : completedHilbert.E => ‖a‖ ^ 2) hq
      _ = ∫ q, ‖hg.toLp g q‖ ^ 2 ∂νrow := by
        simpa only [Measure.restrict_univ] using
          QG.Scalar.Binding.NativeDensity.J_sqIntegral completedHilbert hdom (hg.toLp g) MeasurableSet.univ
      _ = ∫ q, ‖g q‖ ^ 2 ∂νrow := by
        apply integral_congr_ae
        exact hg.coeFn_toLp.mono fun _ hq => congrArg (fun a : completedHilbert.E => ‖a‖ ^ 2) hq
      _ = ‖v‖ ^ 2 := (hraw k u).2

end QG.Scalar.Integration.RegisteredLineReference
