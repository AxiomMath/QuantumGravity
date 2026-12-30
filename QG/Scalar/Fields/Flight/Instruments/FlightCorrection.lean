import QG.Canonical.StationRows
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes

/-! Installed correction columns and selected rows are bounded finite syntheses. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Shares
open Canonical.StationFlags (AxisIndex)
open Canonical.StationSources (corrected)
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private abs_entry_le_frobenius from QG.Scalar.Measurements.Stations.Pulses.StationSkewCorrectAxes

set_option autoImplicit false

private theorem flight_dilate_real_sum {ι : Type} [Fintype ι]
    (l : ℝ) (a : ι → ℝ) (f : ι → Amp) :
    dilate l (∑ i, a i • f i) = ∑ i, a i • dilate l (f i) := by
  funext k b
  simp only [dilate, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem flight_correction {ι : Type} [Fintype ι] (E : ℝ) :
    ∃ M : ℝ, ∀ {b l ε : ℝ}, 0 < l → ε ≤ E →
      ∀ {ideal raw installed : AxisIndex ι → Amp}, corrected b l ε ideal raw installed →
      ∀ j, ∃ c : AxisIndex ι → ℝ, (∀ i, |c i| ≤ M) ∧
        dilate l⁻¹ (installed j) =ᵐ[volume] (∑ i, c i • dilate l⁻¹ (raw i)) := by
  refine ⟨E + 1, ?_⟩
  intro b l ε hl hε ideal raw installed h j
  obtain ⟨B, hB, _, hEq⟩ := h.2.2
  refine ⟨fun i => B i j, ?_, ?_⟩
  · intro i
    have hDiff : |(B - 1) i j| ≤ E :=
      ((abs_entry_le_frobenius (B - 1) i j).trans hB).trans hε
    have hOne : |(1 : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc
      |B i j| = |(B - 1) i j + (1 : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) i j| := by
        rw [Matrix.sub_apply, sub_add_cancel]
      _ ≤ E + 1 := (abs_add_le _ _).trans (add_le_add hDiff hOne)
  · exact (dilate_congr_amp (inv_pos.mpr hl) (hEq j)).trans
      (EventuallyEq.of_eq (flight_dilate_real_sum l⁻¹ (fun i => B i j) raw))

theorem flight_selection {N : ℕ} {k : Scale N} (A : Canonical.StationRows.Layout k) :
    ∃ M : ℝ, ∀ (l : ℝ) (raw : A.Ports → Amp) (i : k.Ports),
      ∃ (c : Fin A.rows → ℝ) (p : Fin A.rows → A.Ports), (∀ j, |c j| ≤ M) ∧
        dilate l⁻¹ (A.selected raw i) =ᵐ[volume] (∑ j, c j • dilate l⁻¹ (raw (p j))) := by
  refine ⟨1, ?_⟩
  intro l raw i
  let a := A.select i.1.1
  let c (j : Fin A.rows) := A.mixing i.2.1 i.2.2 j a
  let p (j : Fin A.rows) : A.Ports := ((j, i.1.2), i.2)
  refine ⟨c, p, ?_, EventuallyEq.of_eq (flight_dilate_real_sum l⁻¹ c (fun j => raw (p j)))⟩
  intro j
  have hCol := congrArg (fun M : Matrix (Fin A.rows) (Fin A.rows) ℝ => M a a)
    (A.orthogonal i.2.1 i.2.2)
  have hNorm : (∑ r, (c r)^2) = 1 := by
    simpa only [c, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, Matrix.one_apply,
      ite_true] using hCol
  apply (sq_le_one_iff_abs_le_one (c j)).mp
  rw [← hNorm]
  exact Finset.single_le_sum (fun r _ => sq_nonneg (c r)) (Finset.mem_univ j)

end QG.Scalar.Fields
