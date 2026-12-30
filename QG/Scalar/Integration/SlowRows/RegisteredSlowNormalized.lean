import QG.Scalar.Integration.SlowRows.RegisteredSlowContactLimit
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactSpatial
import QG.Scalar.Integration.SlowRows.RegisteredSlowCubePrice
import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddle
import QG.Scalar.Integration.SlowRows.RegisteredSlowPrice

/-! The normalized slow contact on sharp annular counts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (legEnergy)
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The normalized contact for two meeting cube modes has the cube price on
the sharp annular block and commutes with physical spatial translations. -/
theorem slow_normalized_contact (c : Constants) {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (a d : WickVertexCubeLabel N) {k : ℕ}
    (hk : 2 ≤ r k)
    (ha : ∃ p ∈ WickVertexShellCell.region (⟨a.ring, a.cell⟩ : WickVertexShellCell N),
      p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k))
    (hd : ∃ p ∈ WickVertexShellCell.region (⟨d.ring, d.cell⟩ : WickVertexShellCell N),
      p ∈ wickVertexPhysicalShell (slowCubeScale k) (slowCubeWidth k))
    (M : ℕ) (q j i : Fin (wickVertexCubeDimension l)) :
    let T := slowMiddle (wickVertexCubeColumns C l completedSectors) k M q j i
    let P (n : ℕ) := (slowAnnularCount c (slowCubeLo c) (slowCubeHi c) k).P {(n : ℝ)}
    ∃ Y : Op completedHilbert, ‖Y‖ ≤ slowCubePrice N k M ∧ P (M+3) * Y * P M = Y ∧
      (∀ u v, ⟪u, Y v⟫_ℂ =
        slowContactForm completedSectors c.hbar T C a d (P (M+3) u) (P M v)) ∧
      ∀ y, Commute Y (unitaryOp (countSpatial completedSectors c.hbar y)) := by
  intro T P
  let ann := legEnergy c ⁻¹'
    Icc (slowCubeLo c / (r k * Real.sqrt (Real.log (r k)))) (slowCubeHi c / r k)
  have hAnn : MeasurableSet ann := Canonical.CellRegion.legEnergy_measurable c measurableSet_Icc
  obtain ⟨U, hU, hP, hRead, hComm⟩ :=
    slow_contact_spatial_block completedSectors c.quantum.ne' T hAnn M
      (C.amplitude a) (C.amplitude d) (B := slowCubeBound N k)
      (fun s => ae_of_all _ fun x => slow_cube_mode_sup C hk a ha x s)
      (fun s => ae_of_all _ fun x => slow_cube_mode_sup C hk d hd x s)
      (fun _ hx s => congrFun (slow_cube_mode_zero_off C c hk a ha hx) s)
      (fun _ hx s => congrFun (slow_cube_mode_zero_off C c hk d hd hx) s)
  let D : ℝ := (2 * Real.pi)^3
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(D : ℂ)⁻¹ • U, ?_, ?_, ?_, fun y => (hComm y).smul_left _⟩
  · let B := slowCubeBound N k
    let s : ℝ := Fintype.card (Spins 1)
    have hT : ‖T‖ ≤ slowMiddlePrice k M :=
      slowMiddle_norm_le (wickVertexCubeColumns C l completedSectors) k M q j i
    change ‖U‖ ≤ ‖T‖ * (s * (D * B^2)) * Real.sqrt ((M : ℝ) + 3) * Real.sqrt M at hU
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hD.le]
    calc
      _ ≤ D⁻¹ * (‖T‖ * (s * (D * B^2)) * Real.sqrt ((M : ℝ) + 3) * Real.sqrt M) :=
        mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hD.le)
      _ = ‖T‖ * (s * B^2) * Real.sqrt ((M : ℝ) + 3) * Real.sqrt M := by
        field_simp [hD.ne']
      _ ≤ slowCubePrice N k M := by
        unfold slowCubePrice
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hT (by positivity)) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
  · change P (M+3) * U * P M = U at hP
    rw [mul_smul_comm, smul_mul_assoc, hP]
  · intro u v
    rw [smul_apply, inner_smul_right, hRead, slowContactForm, div_eq_mul_inv]
    exact mul_comm _ _

end QG.Scalar.Integration.RegisteredSplitting
